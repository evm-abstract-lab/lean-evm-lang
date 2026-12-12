import EvmLang.Primitives
import EvmLang.ErrorWindow
import EvmLang.PackedWindow
import EvmSemantics.Machine.MachineState
import EvmSemantics.Crypto.Keccak256

/-!
The structured language's *pure* builtins. The arguments are the entire input.
None of these operations can read storage, charge gas, branch to an external
contract or inspect the execution context. A failed precondition is an absent
derivation, never an EVM revert. A verified program must discharge every
reachable precondition, including inside functions.

* `len(bytes)` gives a mathematical length, `length.to_uint(n)` requires a fit.
  `bytes.zeros(32)` and the ordinary byte operations accept evaluated EVM
  integers. The `exact.*` variants take mathematical offsets and lengths.
* `view.read(buffer, start, size, at, count)` and `view.write(buffer, start,
  size, at, data)` use a window in the explicitly supplied buffer version.
  After a write pass the **new** buffer to all live views. Previously bound
  byte values are snapshots. `snapshot_copy` and `copy_forward` take the
  source offset, destination offset and length in that order.
* `with_byte(xs, i, v)` stores the low eight bits of v at an existing
  position. `cast<int8>(n)` sign-extends the low eight bits and
  `cast<uint8>(n)` zero-extends them. Neither changes ordinary arithmetic.
* `field.at1<uint112, uint112, uint32>(old)` selects the middle field.
  `with_field.at1<...>(old, replacement)` computes a new entire snapshot.
  The index is static, zero-based and MSB first, including Boolean fields.
* `slot.mapping(root, key)`, `slot.mapping_bytes(root, rawKey)`,
  `slot.array(root, index)`, `slot.strided(root, index, stride)`,
  `slot.packed<uint16>(root, index)` and `slot.offset(base, displacement)`
  compute positions only. Packed arrays return (slot, bit offset from LSB).
* `abi.encode<address, uint256, bytes>(to, n, data)` explicitly names the
  field types. A selector, when present, is a separate byte prefix. The
  strict `abi.decode` and `abi.is_canonical` use the same canonical encoding.
* `abi.error_words_window(before, p, message, start, count)` reads
  the requested bytes after constructing Error(string) with padded words.
  `abi.error_copy_window` writes only the actual message bytes after its
  header and retains the preceding image in unwritten padding.
* `reply.success`, `reply.data` and `reply.unpack` project a bound CallResult.
  They depend only on the saved value, even across later calls.
-/

namespace EvmLang.High
open EvmSemantics EvmLang.Pure

/-- Storage layouts and hashes use the very same hash symbol as the reference
    model. The kernel does not assume any collision resistance or substitute
    a concrete digest. The pinned execution library supplies its evaluator. -/
def digest (xs : Octets) : UInt256 := keccak256 ⟨xs.toArray⟩

def be32 (v : UInt256) : Octets :=
  (Data.Bytes.natToBytesPadded v.toNat 32).data.toList

namespace Slot

def mappingBytes (root : UInt256) (key : Octets) : UInt256 :=
  digest (key ++ be32 root)

def mapping (root key : UInt256) : UInt256 := mappingBytes root (be32 key)

def arrayBase (root : UInt256) : UInt256 := digest (be32 root)

def strided (root index stride : UInt256) : UInt256 :=
  arrayBase root + index * stride

/-- Integer packing uses whole bytes and never straddles a slot. Padding in
    the highest bits of a partially occupied slot is not a new element. -/
def packed (root index : UInt256) (f : Field) : Option (UInt256 × UInt256) := do
  guard (f.validByte && f.width ≤ 256)
  let count := 256 / f.width
  return (arrayBase root + UInt256.ofNat (index.toNat / count),
    UInt256.ofNat (index.toNat % count * f.width))

theorem mapping_expansion (root key : UInt256) :
    mapping root key = keccak256 ⟨(be32 key ++ be32 root).toArray⟩ := rfl

theorem nested_mapping (root first second : UInt256) :
    mapping (mapping root first) second =
      digest (be32 second ++ be32 (digest (be32 first ++ be32 root))) := rfl

end Slot

namespace Window

def read (buffer : Octets) (start size offset count : Nat) : Option Octets := do
  let view ← Octets.strict buffer start size
  Octets.strict view offset count

def write (buffer : Octets) (start size offset : Nat) (data : Octets) : Option Octets := do
  let view ← Octets.strict buffer start size
  guard (Octets.InRange view offset data.length)
  Octets.replace buffer (start + offset) data

theorem write_preserves_size {buf data result : Octets} {start size offset : Nat}
    (ok : write buf start size offset data = some result) :
    start + size ≤ buf.length ∧ offset + data.length ≤ size ∧
    result = buf.take (start + offset) ++ data ++ buf.drop (start + offset + data.length) ∧
    result.length = buf.length := by
  unfold write at ok
  cases h : Octets.strict buf start size with
  | none => simp [h] at ok
  | some view =>
    obtain ⟨⟨a,b⟩,_,c⟩ := Octets.strict_exact h
    by_cases fit : Octets.InRange view offset data.length
    · simp [h, fit, guard] at ok
      unfold Octets.InRange at fit
      exact ⟨by omega, by omega, (Octets.replace_exact ok).2⟩
    · simp [h, fit, guard] at ok
      cases ok

end Window

namespace Abi

/-- Fixed-layout scalar fields and dynamic bytes are sufficient for a flat
    argument list. Nested layouts can be built explicitly from these bytes. -/
def valid : Field → Bool
  | .boolean | .tail | .address => true
  | .fixed n => 0 < n && n ≤ 32
  | f => f.validByte

private def readNat (xs : Octets) : Nat :=
  Data.Bytes.bytesToBigEndianNat ⟨xs.toArray⟩

/-- An exact offset, length or address never wraps merely because the wire
    format has a bounded field. -/
def fit (n : Nat) : Option UInt256 :=
  if n < UInt256.size then some (.ofNat n) else none

theorem fit_exact {n : Nat} {v : UInt256} (h : fit n = some v) :
    v.toNat = n ∧ n < UInt256.size := by
  unfold fit at h
  split at h
  · rename_i bound
    cases h
    exact ⟨Nat.mod_eq_of_lt bound, bound⟩
  · contradiction

private def staticEncode (f : Field) (v : Scalar) : Option Octets := do
  match f, v with
  | .fixed n, .bytes xs =>
    guard (xs.length == n)
    return xs ++ List.replicate (32 - n) 0
  | .boolean, .boolean b => return be32 (if b then 1 else 0)
  | .tail, _ | .fixed _, _ | .boolean, _ => none
  | _, _ =>
    let x ← v.numeric
    -- No implicit masking: a narrow layout must have a matching value.
    guard ((f.decode x.toNat).numeric == some x)
    return be32 x

/-- ABI offsets are relative to the argument list. Dynamic tails are placed
    in field order and independently rounded up to a multiple of 32. -/
def encode (fields : List Field) (args : List Scalar) : Option Octets := do
  guard (fields.all valid && fields.length == args.length)
  let mut heads : List Octets := []
  let mut tails : List Octets := []
  let mut offset := fields.length * 32
  for (f, v) in fields.zip args do
    if let .tail := f then
      let .bytes xs := v | none
      let n ← fit xs.length
      let p ← fit offset
      let padding := (32 - xs.length % 32) % 32
      heads := be32 p :: heads
      tails := (be32 n ++ xs ++ List.replicate padding 0) :: tails
      offset := offset + 32 + xs.length + padding
    else heads := (← staticEncode f v) :: heads
  return heads.reverse.flatten ++ tails.reverse.flatten

/-- Decode only a candidate. Re-encoding below rejects bad padding, offsets,
    overlaps, noncanonical booleans, high bits, misalignment and trailing data.
    All reads use bounded input slices even on an enormous encoded length. -/
private def candidate (fields : List Field) (xs : Octets) : Option (List Scalar) := do
  guard (fields.all valid)
  let mut values : List Scalar := []
  let mut pos := 0
  let mut expectedTail := 32 * fields.length
  for field in fields do
    let head ← Octets.strict xs pos 32
    match field with
    | .fixed n => values := .bytes (head.take n) :: values
    | .tail =>
      let offset := readNat head
      -- Reject overlapping tails before copying any further data. A hostile
      -- offset table must not replicate one large slice once per entry.
      guard (offset == expectedTail)
      let n := readNat (← Octets.strict xs offset 32)
      let payload ← Octets.strict xs (offset + 32) n
      values := .bytes payload :: values
      expectedTail := offset + 32 + n + (32 - n % 32) % 32
    | _ => values := field.decode (readNat head) :: values
    pos := pos + 32
  return values.reverse

def decode (fields : List Field) (xs : Octets) : Option (List Scalar) := do
  let values ← candidate fields xs
  guard (encode fields values = some xs)
  return values

theorem decode_exact {fields : List Field} {xs : Octets} {values : List Scalar}
    (ok : decode fields xs = some values) : encode fields values = some xs := by
  unfold decode at ok
  cases h : candidate fields xs with
  | none => simp [h] at ok
  | some vs =>
    by_cases exactBytes : encode fields vs = some xs
    · simp [h, exactBytes, guard] at ok
      subst values
      exact exactBytes
    · simp [h, exactBytes, guard] at ok
      cases ok

end Abi

/-- Selecting a field is a projection on a previously obtained snapshot. -/
def projectField (fields : List Field) (index : Nat) (old : UInt256) : Option Scalar := do
  let values ← Layout.unpackBits fields old
  values[index]?

/-- Repacking retains *all* other components of that same snapshot, even if
    the underlying storage has since changed. -/
def withField (fields : List Field) (index : Nat) (old : UInt256)
    (v : Scalar) : Option UInt256 := do
  let values ← Layout.unpackBits fields old
  guard (index < values.length)
  Layout.packBits fields (values.set index v)

theorem withField_expansion {fields : List Field} {index : Nat} {old new : UInt256}
    {v : Scalar} (ok : withField fields index old v = some new) :
    ∃ values, Layout.unpackBits fields old = some values ∧ index < values.length ∧
      Layout.packBits fields (values.set index v) = some new ∧
      ∀ i, i ≠ index → (values.set index v)[i]? = values[i]? := by
  unfold withField at ok
  cases h : Layout.unpackBits fields old with
  | none => simp [h] at ok
  | some vs =>
    by_cases fit : index < vs.length
    · simp [h, fit, guard] at ok
      refine ⟨vs, rfl, fit, ok, ?_⟩
      intro i ne
      simp [Ne.symm ne]
    · simp [h, fit, guard] at ok
      cases ok

private structure Primitive where
  inputs : List Kind
  outputs : List Kind
  eval : List Scalar → Option (List Scalar)

private def unaryNum (f : UInt256 → Scalar) : Primitive :=
  ⟨[.number], [.number], fun
    | [a] => do return [f (← a.numeric)]
    | _ => none⟩

private def pairNum (kind : Kind) (f : UInt256 → UInt256 → Scalar) : Primitive :=
  ⟨[.number, .number], [kind], fun
    | [a,b] => do return [f (← a.numeric) (← b.numeric)]
    | _ => none⟩

private def pairLength (kind : Kind) (f : Nat → Nat → Option Scalar) : Primitive :=
  ⟨[.length, .length], [kind], fun
    | [.length a, .length b] => do return [← f a b]
    | _ => none⟩

private def byteMap (kind : Kind) (f : Octets → Scalar) : Primitive :=
  ⟨[.bytes], [kind], fun
    | [.bytes a] => some [f a]
    | _ => none⟩

private def binaryBytes (kind : Kind) (f : Octets → Octets → Scalar) : Primitive :=
  ⟨[.bytes, .bytes], [kind], fun
    | [.bytes a, .bytes b] => some [f a b]
    | _ => none⟩

private def pureOp (op : Op) : Option Primitive := do
  let (ins, outs) ← op.signature
  return ⟨ins, outs, op.eval⟩

private def commonOps : List (String × Op) :=
  [("+",.add),("-",.sub),("*",.mul),("/",.div),("%",.mod),("&",.bitAnd),("|",.bitOr),
   ("^",.bitXor),("<<",.shl),(">>",.shr),("==",.equal),("!=",.ne),("<",.lt),(">",.gt),
   ("++",.concat),("evm.addmod",.addmod),("evm.mulmod",.mulmod),("evm.exp",.exp),
   ("evm.not",.bitNot),("evm.byte",.byteAt),("evm.clz",.clz),("evm.sdiv",.sdiv),
   ("evm.smod",.smod),("evm.sar",.sar),("evm.slt",.slt),("evm.sgt",.sgt),
   ("evm.signextend",.signextend),("slice",.slice),("slice_zero_padded",.padded),
   ("slice_clamped",.clamped),("with_bytes",.replace),("append",.concat)]

/-- Constant field names keep the result type unambiguous on a mixed layout.
    Widths are positive and sum to 256, so every index has at most 3 digits. -/
private def fieldIndex (s : String) : Option Nat := do
  let chars := s.toList
  guard (0 < chars.length && chars.length ≤ 3 && chars.all Char.isDigit)
  let index := chars.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0
  guard (index.repr == s)
  return index

private def fieldPrimitive (name : String) (fs : List Field) : Option Primitive := do
  guard (Layout.validBits fs)
  if name.startsWith "field.at" then
    let i ← fieldIndex (name.drop 8).toString
    let f ← fs[i]?
    return ⟨[.number], [fieldKind f], fun
      | [x] => do return [← projectField fs i (← x.numeric)]
      | _ => none⟩
  guard (name.startsWith "with_field.at")
  let i ← fieldIndex (name.drop 13).toString
  let f ← fs[i]?
  return ⟨[.number, fieldKind f], [.number], fun
    | [x,v] => do return [.uint (← withField fs i (← x.numeric) v)]
    | _ => none⟩

private def exactSlice (f : Octets → Nat → Nat → Option Octets) : Primitive :=
  ⟨[.bytes,.length,.length], [.bytes], fun
    | [.bytes xs,.length offset,.length n] => do return [.bytes (← f xs offset n)]
    | _ => none⟩

private def copy (f : Octets → Nat → Nat → Nat → Option Octets) : Primitive :=
  ⟨[.bytes,.number,.number,.number], [.bytes], fun
    | [.bytes xs,src,dst,size] => do
      let count := (← size.numeric).toNat
      let fromPos := (← src.numeric).toNat
      let toPos := (← dst.numeric).toNat
      -- Check preconditions first, without allocating an edit per byte.
      guard (Octets.InRange xs fromPos count ∧ Octets.InRange xs toPos count)
      return [.bytes (← f xs fromPos toPos count)]
    | _ => none⟩

/-- The numerical address view takes the low 160 bits. It does not
    require canonical ABI padding or assert that the value is an account. -/
def addressWord (x : UInt256) : UInt256 :=
  x &&& (0xffffffffffffffffffffffffffffffffffffffff : UInt256)

/-- Decode the legacy Solidity bytes/string length from an already
    sampled word. This is a total arithmetic operation. Even a malformed
    even header uses all seven bits of the shifted low byte. -/
def storageBytesLength (word : UInt256) : UInt256 :=
  if (UInt256.land word 1).toNat == 0 then UInt256.div (UInt256.land word 255) 2
  else UInt256.div word 2

/-- EVM word alignment. Addition of 31 wraps before unsigned division.
    A dynamic byte value also needs a length word, added modulo 2^256. -/
def ceil32Word (length : UInt256) : UInt256 :=
  UInt256.mul (UInt256.div (UInt256.add 31 length) 32) 32

def dynamicByteSize (length : UInt256) : UInt256 := UInt256.add 32 (ceil32Word length)

private def cast (f : Field) : Option Primitive := do
  match f with
  | .address => return unaryNum (fun x => .uint (addressWord x))
  | .uint n | .sint n =>
    guard (0 < n && n ≤ 256)
    return unaryNum (fun x => f.decode x.toNat)
  | _ => none

private def errorWindow (copied : Bool) : Primitive :=
  ⟨[.bytes,.number,.bytes,.number,.number], [.bytes], fun
    | [.bytes before,base,.bytes message,start,count] => do
      let out := ErrorWindow.project copied ⟨before.toArray⟩ (← base.numeric) ⟨message.toArray⟩
        (← start.numeric).toNat (← count.numeric).toNat
      return [.bytes out.data.toList]
    | _ => none⟩

private def builtin (name : String) (fs : List Field) : Option Primitive := do
  match name with
  | "pack_bits" => pureOp (.packBits fs)
  | "unpack_bits" => pureOp (.unpackBits fs)
  | "pack_bytes" => pureOp (.packBytes fs)
  | "unpack_bytes" => pureOp (.unpackBytes fs)
  | "cast" =>
    let [f] := fs | none
    cast f
  | "abi.packed_store" =>
    guard (PackedWindow.valid fs)
    return ⟨.bytes :: List.replicate (2 * fs.length) .number, [.bytes], fun
      | .bytes xs::args => do
        let out ← PackedWindow.stores ⟨xs.toArray⟩ args.reverse
        return [.bytes out.data.toList]
      | _ => none⟩
  | "abi.packed_window" =>
    guard (PackedWindow.valid fs)
    return ⟨[.bytes,.number,.number], [.bytes], fun
      | [.bytes xs,p,n] => do
        return [.bytes (PackedWindow.read fs xs (← p.numeric).toNat (← n.numeric).toNat)]
      | _ => none⟩
  | "abi.encode" =>
    guard (fs.all Abi.valid)
    return ⟨fs.map fieldKind, [.bytes], fun vs => do return [.bytes (← Abi.encode fs vs)]⟩
  | "abi.decode" =>
    guard (fs.all Abi.valid)
    return ⟨[.bytes], fs.map fieldKind, fun
      | [.bytes xs] => Abi.decode fs xs
      | _ => none⟩
  | "abi.is_canonical" =>
    guard (fs.all Abi.valid)
    return byteMap .boolean (fun xs => .boolean (Abi.decode fs xs).isSome)
  | "slot.packed" =>
    let [f] := fs | none
    guard (f.validByte && f.width ≤ 256)
    return ⟨[.number,.number], [.number,.number], fun
      | [root,index] => do
        let (p,o) ← Slot.packed (← root.numeric) (← index.numeric) f
        return [.uint p, .uint o]
      | _ => none⟩
  | _ =>
    if !fs.isEmpty then return ← fieldPrimitive name fs
    match name with
    | "!" => return ⟨[.boolean], [.boolean], fun
      | [.boolean b] => some [.boolean (!b)]
      | _ => none⟩
    | "<=" => return pairNum .boolean (fun a b => .boolean (decide (a ≤ b)))
    | ">=" => return pairNum .boolean (fun a b => .boolean (decide (b ≤ a)))
    | "evm.iszero" => return unaryNum (fun a => .uint (if a == 0 then 1 else 0))
    | "evm.keccak256" => return byteMap .bytes (fun xs => .bytes (be32 (digest xs)))
    | "slot.mapping" => return pairNum .number (fun a b => .uint (Slot.mapping a b))
    | "slot.mapping_bytes" => return ⟨[.number,.bytes], [.number], fun
      | [root,.bytes key] => do return [.uint (Slot.mappingBytes (← root.numeric) key)]
      | _ => none⟩
    | "slot.offset" => return pairNum .number (fun a b => .uint (a + b))
    | "slot.array" => return pairNum .number (fun a b => .uint (Slot.arrayBase a + b))
    | "slot.strided" => return ⟨[.number,.number,.number], [.number], fun
      | [a,b,c] => do return [.uint (Slot.strided (← a.numeric) (← b.numeric) (← c.numeric))]
      | _ => none⟩
    | "bytes.zeros" => return ⟨[.number], [.bytes], fun
      | [n] => do return [.bytes (List.replicate (← n.numeric).toNat 0)]
      | _ => none⟩
    | "bytes.equal" => return binaryBytes .boolean (fun a b => .boolean (a == b))
    | "reply.success" => return ⟨[.reply], [.boolean], fun
      | [.reply flag _] => some [.boolean flag]
      | _ => none⟩
    | "reply.data" => return ⟨[.reply], [.bytes], fun
      | [.reply _ data] => some [.bytes data]
      | _ => none⟩
    | "reply.unpack" => return ⟨[.reply], [.boolean,.bytes], fun
      | [.reply flag data] => some [.boolean flag,.bytes data]
      | _ => none⟩
    | "freeze" => return byteMap .bytes Scalar.bytes
    | "buffer.view" => return pairNum .view (fun start count => .view start count)
    | "abi.error_words_window" => return errorWindow false
    | "abi.error_copy_window" => return errorWindow true
    | "overlay" => return ⟨[.bytes,.number,.bytes], [.bytes], fun
      | [.bytes xs,p,.bytes ys] => do
        let offset := (← p.numeric).toNat
        let out := MachineState.writeBytes ⟨xs.toArray⟩ ⟨ys.toArray⟩ offset
        return [.bytes out.data.toList]
      | _ => none⟩
    | "with_byte" => return ⟨[.bytes,.number,.number], [.bytes], fun
      | [.bytes xs,p,v] => do
        let byte := UInt8.ofNat (← v.numeric).toNat
        return [.bytes (← Octets.replace xs (← p.numeric).toNat [byte])]
      | _ => none⟩
    | "byte_at" => return ⟨[.bytes,.number], [.number], fun
      | [.bytes xs,p] => do return [.uint (.ofUInt8 (← xs[(← p.numeric).toNat]?))]
      | _ => none⟩
    | "snapshot_copy" => return copy Octets.snapshotCopy
    | "copy_forward" => return copy Octets.copyForward
    | "view.read" => return ⟨[.bytes,.number,.number,.number,.number], [.bytes], fun
      | [.bytes xs,p,n,i,k] => do
        return [.bytes (← Window.read xs (← p.numeric).toNat (← n.numeric).toNat
          (← i.numeric).toNat (← k.numeric).toNat)]
      | _ => none⟩
    | "view.write" => return ⟨[.bytes,.number,.number,.number,.bytes], [.bytes], fun
      | [.bytes xs,p,n,i,.bytes data] => do
        return [.bytes (← Window.write xs (← p.numeric).toNat (← n.numeric).toNat
          (← i.numeric).toNat data)]
      | _ => none⟩
    | "len" => return byteMap .length (fun xs => .length xs.length)
    | "length.of_uint" => return ⟨[.number], [.length], fun
      | [x] => do return [.length (← x.numeric).toNat]
      | _ => none⟩
    | "length.to_uint" => return ⟨[.length], [.number], fun
      | [.length n] => do return [.uint (← Abi.fit n)]
      | _ => none⟩
    | "length.add" => return pairLength .length (fun a b => some (.length (a + b)))
    | "length.sub" => return pairLength .length (fun a b =>
        if b ≤ a then some (.length (a - b)) else none)
    | "length.mul" => return pairLength .length (fun a b => some (.length (a * b)))
    | "length.le" => return pairLength .boolean (fun a b => some (.boolean (decide (a ≤ b))))
    | "length.lt" => return pairLength .boolean (fun a b => some (.boolean (decide (a < b))))
    | "length.eq" => return pairLength .boolean (fun a b => some (.boolean (a == b)))
    | "exact.zeros" => return ⟨[.length], [.bytes], fun
      | [.length n] => some [.bytes (List.replicate n 0)]
      | _ => none⟩
    | "exact.slice" => return exactSlice Octets.strict
    | "exact.slice_zero_padded" =>
      return exactSlice (fun xs p n => some (Octets.padded xs p n))
    | "exact.slice_clamped" =>
      return exactSlice (fun xs p n => some (Octets.clamped xs p n))
    | "exact.with_bytes" => return ⟨[.bytes,.length,.bytes], [.bytes], fun
      | [.bytes xs,.length p,.bytes ys] => do return [.bytes (← Octets.replace xs p ys)]
      | _ => none⟩
    | "abi.ceil32" => return unaryNum (fun n => .uint (ceil32Word n))
    | "abi.dynamic_size" => return unaryNum (fun n => .uint (dynamicByteSize n))
    | "storage.bytes_length" => return unaryNum (fun word => .uint (storageBytesLength word))
    | "bool.word" => return ⟨[.boolean], [.number], fun
      | [.boolean b] => some [.uint (if b then 1 else 0)]
      | _ => none⟩
    | _ => pureOp (← commonOps.lookup name)

def valueSignature (name : String) (fields : List Field) : Option (List Kind × List Kind) :=
  (builtin name fields).map (fun op => (op.inputs, op.outputs))

/-- The evaluator verifies both sides of the same static signature. Empty
    output lists are tuples of arity zero, never control-flow exceptions. -/
def valueEval (name : String) (fields : List Field) (args : List Scalar) :
    Option (List Scalar) := do
  let op ← builtin name fields
  guard (op.inputs = args.map ScalarKind)
  let vs ← op.eval args
  guard (op.outputs = vs.map ScalarKind)
  return vs

theorem packed_window_value {fields} (valid : PackedWindow.valid fields = true)
    (xs : Octets) (p n : UInt256) :
    valueEval "abi.packed_window" fields [.bytes xs,.uint p,.uint n] =
      some [.bytes (Octets.padded xs p.toNat n.toNat)] := by
  simp [valueEval, builtin, valid, guard, ScalarKind, Scalar.numeric, PackedWindow.read_exact]

theorem packed_store_value {fields} (valid : PackedWindow.valid fields = true)
    {base out : ByteArray} {args : List Scalar}
    (types : args.map ScalarKind = List.replicate (2 * fields.length) .number)
    (ok : PackedWindow.stores base args.reverse = some out) :
    valueEval "abi.packed_store" fields (.bytes base.data.toList::args) =
      some [.bytes out.data.toList] := by
  simp [valueEval, builtin, valid, guard, ScalarKind, types, ok]

theorem valueEval_typed {name : String} {fields : List Field} {args values : List Scalar}
    (h : valueEval name fields args = some values) :
    valueSignature name fields = some (args.map ScalarKind, values.map ScalarKind) := by
  unfold valueEval valueSignature at *
  cases op : builtin name fields with
  | none => simp [op] at h
  | some p =>
    by_cases a : p.inputs = args.map ScalarKind
    · cases b : p.eval args with
      | none => simp [op, a, guard, b] at h
      | some vs =>
        by_cases c : p.outputs = vs.map ScalarKind
        · simp [op, a, guard, b, c] at h
          subst values
          simp [a,c]
        · simp [op, a, guard, b, c] at h
          cases h
    · simp [op, a, guard] at h
      cases h

/-- Preflight for clients evaluating individual operations on untrusted
    data. Count input bytes as well as any independent length requests.
    The allowance for ABI covers one head, one length and padding per field.
    This is deliberately conservative. It does not meter CPU or cumulative
    allocations across a program, and is not a semantic EVM gas limit. -/
def byteDemand (name : String) (fields : List Field) (args : List Scalar) : Nat :=
  let bytes := (args.map fun v => match v with
    | .bytes xs | .reply _ xs => xs.length
    | _ => 0).sum
  bytes + match name, args with
  | "abi.packed_store", _::args => PackedWindow.demand args
  | "abi.packed_window", [_,_,n] => (n.numeric.map UInt256.toNat).getD 0
  | "bytes.zeros", [n] | "slice_zero_padded", [_,_,n] =>
    (n.numeric.map UInt256.toNat).getD 0
  | "abi.error_words_window", [_,_,_,_,n] | "abi.error_copy_window", [_,_,_,_,n] =>
    128 + (n.numeric.map UInt256.toNat).getD 0
  | "overlay", [_,p,.bytes (_::_)] => (p.numeric.map UInt256.toNat).getD 0
  | "exact.zeros", [.length n] | "exact.slice_zero_padded", [_,_,.length n] => n
  | "abi.encode", _ => fields.length * 96
  | "pack_bytes", _ => (fields.map Field.width).sum / 8
  | "evm.keccak256", _ | "slot.array", _ | "slot.strided", _
  | "slot.packed", _ | "slot.mapping_bytes", _ | "slot.mapping", _ => 64
  | _, _ => 0

/-- `.error n` reports the unfulfilled byte demand to the tool. An invalid
    language operation and a successful one remain `.ok none` and
    `.ok (some values)`, respectively. -/
def valueEvalWithin (budget : Nat) (name : String) (fields : List Field)
    (args : List Scalar) : Except Nat (Option (List Scalar)) :=
  let n := byteDemand name fields args
  if n ≤ budget then .ok (valueEval name fields args) else .error n

theorem valueEvalWithin_exact {budget name fields args result}
    (ok : valueEvalWithin budget name fields args = .ok result) :
    valueEval name fields args = result := by
  unfold valueEvalWithin at ok
  dsimp only at ok
  split at ok
  · exact Except.ok.inj ok
  · contradiction

end EvmLang.High
