import EvmLang.Layout
import EvmSemantics.Machine.MachineState

/-!
An ordered packed layout over the *observed* bytes of a memory window.
Each field consumes its own byte width with no ABI padding. Only its raw
bytes are needed for hashing, so a numeric field keeps its big-endian
representation. The caller has already evaluated the actual start and
length as EVM words, including any wrapped address calculations.
-/
namespace EvmLang.High.PackedWindow

/-- One nonempty prefix per source word. A dynamic tail or a bit field
    does not describe a fixed-width packed write. -/
def valid (fields : List Field) : Bool :=
  !fields.isEmpty && fields.all (fun f => f.validByte && f.width ≤ 256)

def size : List Field → Nat
  | [] => 0
  | f::fs => f.width / 8 + size fs

/-- Resolve the fields in order against one immutable snapshot. Only
    word *starts* in the original program use modular arithmetic. -/
def parts (xs : Octets) (start : Nat) : List Field → List Octets
  | [] => []
  | f::fs =>
    let width := f.width / 8
    Octets.padded xs start width :: parts xs (start + width) fs

/-- A changed header may give any length, even zero. In that case no
    assumption about the advertised layout is made. -/
def read (fields : List Field) (xs : Octets) (start count : Nat) : Octets :=
  if count = size fields then (parts xs start fields).flatten
  else Octets.padded xs start count

private theorem split (xs : Octets) (p a b : Nat) :
    Octets.padded xs p a ++ Octets.padded xs (p+a) b = Octets.padded xs p (a+b) := by
  unfold Octets.padded
  rw [List.range_add,List.map_append,List.map_map]
  simp only [Function.comp_def,Nat.add_assoc]

theorem parts_exact (fields : List Field) (xs : Octets) (start : Nat) :
    (parts xs start fields).flatten = Octets.padded xs start (size fields) := by
  induction fields generalizing start with
  | nil => rfl
  | cons f fs ih => simp only [parts,List.flatten_cons,ih,split,size]

/-- No hypothesis on how a field was produced or on the absence of
    overlapping stores, even when the observed length matches. -/
theorem read_exact (fields : List Field) (xs : Octets) (start count : Nat) :
    read fields xs start count = Octets.padded xs start count := by
  unfold read
  split
  · next h => rw [h,parts_exact]
  · rfl

/-- Each field supplies its actual destination and the complete left-aligned
    word at the store site. The logical field width never clips the physical
    write. Evaluating oldest first preserves the trailing bytes of the last
    word and all intervening aliases. The reverse list matches Machine.args. -/
def stores (base : ByteArray) : List Scalar → Option ByteArray
  | [] => some base
  | value::pos::earlier => do
    let before ← stores base earlier
    let offset ← pos.numeric
    let word ← value.numeric
    return EvmSemantics.MachineState.writeBytes before
      (EvmSemantics.Data.Bytes.natToBytesPadded word.toNat 32) offset.toNat
  | _ => none

/-- In addition to the input snapshot, account for the largest right
    endpoint of any physical store. Do not reduce offsets modulo 2^256. -/
def demand : List Scalar → Nat
  | pos::_::rest => max ((pos.numeric.map EvmSemantics.UInt256.toNat).getD 0 + 32) (demand rest)
  | _ => 0

end EvmLang.High.PackedWindow
