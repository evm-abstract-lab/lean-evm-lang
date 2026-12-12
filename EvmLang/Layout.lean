import EvmLang.Octets
import EvmSemantics.Data.UInt256
import EvmSemantics.Data.Bytes

namespace EvmLang
open EvmSemantics

/-- A signed view preserves the 256-bit pattern used by arithmetic. Fields
    describe interpretation and truncation, never a narrower arithmetic mode. -/
inductive Scalar where
  | uint (n : UInt256)
  | sint (n : UInt256)
  | boolean (b : Bool)
  | bytes (xs : Octets)
  /-- Exact byte length. Conversion back to an EVM operand needs a fit check. -/
  | length (n : Nat)
  /-- A view refers to the explicitly shared byte builder at the use site.
      A bytes value obtained from it is an immutable snapshot. -/
  | view (offset count : UInt256)
  /-- Immutable outcome of a completed interaction. Capturing this pair
      neither reexecutes the call nor copies the current return buffer. -/
  | reply (success : Bool) (data : Octets)
  | unit
  deriving Repr, DecidableEq

def Scalar.numeric : Scalar → Option UInt256
  | .uint n | .sint n => some n
  | _ => none

/-- `bool` is one bit. Fixed-size strings and the dynamic tail belong only
    to byte layouts. Numeric widths are always expressed in bits. -/
inductive Field where
  | uint (width : Nat)
  | sint (width : Nat)
  | boolean
  | address
  | fixed (size : Nat)
  | tail
  deriving Repr, DecidableEq

namespace Field

def width : Field → Nat
  | .uint w | .sint w => w
  | .boolean => 1
  | .address => 160
  | .fixed n => 8*n
  | .tail => 0

def validBit : Field → Bool
  | .uint w | .sint w => 0 < w && w ≤ 256
  | .boolean => true
  | _ => false

def validByte : Field → Bool
  | .uint w | .sint w => 0 < w && w ≤ 256 && w%8 == 0
  | .address => true
  | .fixed n => 0 < n
  | _ => false

/-- Reinterpret the low bits as a signed integer, then sign-extend for
    ordinary EVM use. This operation does not touch any storage. -/
def signed (w n : Nat) : Int :=
  let u := n % 2^w
  if u < 2^(w-1) then u else (u : Int) - (2^w : Nat)

def decode (f : Field) (n : Nat) : Scalar :=
  match f with
  | .boolean => .boolean (n%2 == 1)
  | .sint w => .sint (UInt256.ofSignedInt (signed w n))
  | _ => .uint (UInt256.ofNat (n % 2^f.width))

def raw : Field → Scalar → Option Nat
  | .boolean, .boolean b => some (if b then 1 else 0)
  | .uint _, v | .sint _, v | .address, v => v.numeric.map UInt256.toNat
  | _, _ => none

end Field

namespace Layout

def validBits (fields : List Field) : Bool :=
  fields.all Field.validBit && (fields.map Field.width).sum == 256

/-- This internal radix decomposition runs from the least significant
    field to the most significant. The public layout reverses it once. -/
def splitLow : List Nat → Nat → List Nat
  | [], _ => []
  | w::ws, n => (n % 2^w) :: splitLow ws (n / 2^w)

def joinLow : List Nat → List Nat → Nat
  | w::ws, n::ns => n % 2^w + 2^w * joinLow ws ns
  | _, _ => 0

/-- No arithmetic assumptions on user-supplied values are needed during
    packing. Each field independently drops its high bits. -/
theorem join_split (widths : List Nat) (n : Nat) (bound : n < 2^widths.sum) :
    joinLow widths (splitLow widths n) = n := by
  induction widths generalizing n with
  | nil =>
    simp only [List.sum_nil, Nat.pow_zero] at bound
    simp [joinLow, show n = 0 from by omega]
  | cons w ws ih =>
    simp only [List.sum_cons, Nat.pow_add] at bound
    have small : n / 2^w < 2^ws.sum := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm]
      exact bound
    simp only [splitLow, joinLow, Nat.mod_mod, ih _ small]
    exact Nat.mod_add_div n _

theorem full_width_roundtrip (fields : List Field) (n : UInt256)
    (valid : validBits fields = true) :
    let widths := (fields.map Field.width).reverse
    joinLow widths (splitLow widths n.toNat) = n.toNat := by
  apply join_split
  have h : (fields.map Field.width).sum = 256 := by
    simp only [validBits, Bool.and_eq_true, beq_iff_eq] at valid
    exact valid.2
  rw [List.sum_reverse, h]
  exact n.val.isLt

def packBits (fields : List Field) (values : List Scalar) : Option UInt256 := do
  guard (validBits fields && fields.length == values.length)
  let vals ← (fields.zip values).mapM fun (field, value) => field.raw value
  return UInt256.ofNat (joinLow (fields.map Field.width).reverse vals.reverse)

def unpackBits (fields : List Field) (value : UInt256) : Option (List Scalar) := do
  guard (validBits fields)
  let chunks := splitLow (fields.map Field.width).reverse value.toNat
  return fields.zipWith Field.decode chunks.reverse

/-- A dynamic tail must occur exactly at the end. `bool` has no implicit
    byte representation, including in ABI-looking material. -/
def validBytes : List Field → Bool
  | [] => true
  | .tail::fs => fs.isEmpty
  | f::fs => f.validByte && validBytes fs

def packField (f : Field) (v : Scalar) : Option Octets := do
  match f, v with
  | .fixed n, .bytes xs =>
    guard (xs.length == n)
    return xs
  | .tail, .bytes xs => return xs
  | _, _ =>
    let n ← f.raw v
    return (Data.Bytes.natToBytesPadded n (f.width / 8)).data.toList

def packBytes (fields : List Field) (values : List Scalar) : Option Octets := do
  guard (validBytes fields && fields.length == values.length)
  let parts ← (fields.zip values).mapM fun (f,v) => packField f v
  return parts.flatten

private def unpack : List Field → Octets → Option (List Scalar)
  | [], xs => if xs.isEmpty then some [] else none
  | .tail::[], xs => some [.bytes xs]
  | f::fs, xs => do
    let count := f.width / 8
    let data ← Octets.strict xs 0 count
    let v := match f with
      | .fixed _ => Scalar.bytes data
      | _ => f.decode (Data.Bytes.bytesToBigEndianNat ⟨data.toArray⟩)
    return v :: (← unpack fs (xs.drop count))

def unpackBytes (fields : List Field) (xs : Octets) : Option (List Scalar) := do
  guard (validBytes fields)
  unpack fields xs

/-- An elaborator can use this proof to reject an incomplete fixed field
    or an unexpected extra byte before certifying a use site. -/
theorem unpack_fixed_exact (size : Nat) (xs : Octets) :
    unpackBytes [.fixed size] xs = some [.bytes xs] ↔ 0 < size ∧ xs.length = size := by
  simp [unpackBytes, validBytes, Field.validByte, unpack, Field.width, Octets.strict,
    Octets.InRange, Octets.clamped, guard]
  split
  · simp
    by_cases equal : xs.length = size
    · simp [← equal]
      omega
    · by_cases small : size ≤ xs.length
      · have large : ¬xs.length ≤ size := by omega
        simp [small, large, equal]
      · simp [small, equal]
  · exact ⟨fun h => False.elim (by cases h), fun h => False.elim (by omega)⟩

end Layout
end EvmLang
