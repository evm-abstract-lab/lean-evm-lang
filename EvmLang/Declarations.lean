import EvmLang.High
import EvmLang.Values

/-!
A layout declaration expands into an ordinary, explicit layout at the point
of use. A name is a local label. It never permits assuming that two hashes
differ or moving a storage access. The expanded type vector, selected index
and slot computation are in the formal text itself.
-/
namespace EvmLang.High
open EvmSemantics

def labelOK (name : String) : Bool :=
  match name.toList with
  | [] => false
  | head::tail => (head.isAlpha || head == '_') &&
      tail.all (fun c => c.isAlphanum || c == '_')

/-- Only an explicit list of value operations can acquire a layout label.
    This cannot rename, hide or introduce an effectful primitive. -/
def expandName (name : String) : String :=
  if !(name.toList.take 6 == "field.".toList || name.toList.take 11 == "with_field.".toList ||
      name.toList.take 5 == "slot.".toList) then name else
  match (name.toList.splitOn '.').map String.ofList with
  | [kind,label,index] =>
    if (kind == "field" || kind == "with_field") && labelOK label && index.toList.take 2 == "at".toList
    then kind ++ "." ++ index
    else if kind == "slot" && labelOK index &&
        ["mapping","mapping_bytes","offset","array","packed","strided"].contains label
    then "slot." ++ label
    else name
  | _ => name

structure PackedLayout where
  columns : List (String × Field)
  deriving Repr, DecidableEq

def PackedLayout.valid (l : PackedLayout) : Bool :=
  Layout.validBits (l.columns.map Prod.snd) &&
    (l.columns.map Prod.fst).all labelOK && decide (l.columns.map Prod.fst).Nodup

/-- Refuse a label unless its declaration gives a unique static index and
    the emitted spelling resolves to exactly that index. -/
def PackedLayout.select (l : PackedLayout) (label : String) (update : Bool) :
    Option (String × Nat) := do
  let labels := l.columns.map Prod.fst
  let index := labels.idxOf label
  let stem := if update then "with_field" else "field"
  let suffix := ".at" ++ index.repr
  let name := stem ++ "." ++ label ++ suffix
  if l.valid = true ∧ labels.contains label = true ∧ expandName name = stem ++ suffix then
    some (name,index)
  else none

def PackedLayout.field (l : PackedLayout) (label : String) (snapshot : Expr) : Option Expr := do
  let (name,_) ← l.select label false
  return .apply name (l.columns.map Prod.snd) [snapshot]

def PackedLayout.withField (l : PackedLayout) (label : String) (snapshot value : Expr) :
    Option Expr := do
  let (name,_) ← l.select label true
  return .apply name (l.columns.map Prod.snd) [snapshot,value]

theorem PackedLayout.expansion {l : PackedLayout} {label update name index}
    (ok : l.select label update = some (name,index)) :
    l.valid = true ∧ (l.columns.map Prod.fst).contains label = true ∧
    index = (l.columns.map Prod.fst).idxOf label ∧
    expandName name = (if update then "with_field" else "field") ++ (".at" ++ index.repr) := by
  unfold select at ok
  dsimp only at ok
  generalize (if update then "with_field" else "field") = stem at ok ⊢
  split at ok
  · rename_i h
    cases ok
    exact ⟨h.1,h.2.1,rfl,h.2.2⟩
  · contradiction

/-- Slot syntax always computes an ordinary uint256. Nested maps, arrays
    and structures compose as expressions. No load or bounds check here. -/
inductive Location where
  | root (base : Expr)
  | mapping (label : String) (parent : Location) (key : Expr)
  | array (label : String) (parent : Location) (index : Expr)
  | member (label : String) (parent : Location) (delta : Nat)
  deriving Repr

def Location.expand : Location → Option Expr
  | .root e => some e
  | .mapping label parent key => do
    guard (labelOK label)
    return .apply ("slot.mapping." ++ label) [] [← parent.expand,key]
  | .array label parent i => do
    guard (labelOK label)
    return .apply ("slot.array." ++ label) [] [← parent.expand,i]
  | .member label parent delta => do
    guard (labelOK label && decide (delta < UInt256.size))
    return .apply ("slot.offset." ++ label) [] [← parent.expand,.literal (.uint (.ofNat delta))]

/-- Label expansion is the same function at both static and dynamic use. -/
def pureTypes (name : String) := valueSignature (expandName name)
def pureValues (name : String) := valueEval (expandName name)

theorem pureValues_typed {name fs vs out} (h : pureValues name fs vs = some out) :
    pureTypes name fs = some (vs.map Pure.ScalarKind,out.map Pure.ScalarKind) :=
  valueEval_typed h

end EvmLang.High
