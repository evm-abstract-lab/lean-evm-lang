import EvmLang.Syntax

namespace EvmLang

/-- An immutable byte string. Range calculations use natural numbers *after*
    the source operation has evaluated its arguments in the EVM domain. -/
abbrev Octets := List UInt8

namespace Octets

def InRange (xs : Octets) (offset count : Nat) : Prop :=
  offset ≤ xs.length ∧ count ≤ xs.length - offset

instance (xs : Octets) (offset count : Nat) : Decidable (InRange xs offset count) :=
  inferInstanceAs (Decidable (offset ≤ xs.length ∧ count ≤ xs.length - offset))

def clamped (xs : Octets) (offset count : Nat) : Octets :=
  (xs.drop offset).take count

def padded (xs : Octets) (offset count : Nat) : Octets :=
  (Bytes.padded xs offset count).eval

/-- A failed precondition rejects a proposed expression during elaboration.
    It does not add a revert branch to the represented contract. -/
def strict (xs : Octets) (offset count : Nat) : Option Octets :=
  if InRange xs offset count then some (clamped xs offset count) else none

/-- Replacement consumes exactly the number of positions in the new value.
    In particular, it can neither allocate extra space nor clip a write. -/
def replace (xs : Octets) (offset : Nat) (value : Octets) : Option Octets :=
  if InRange xs offset value.length then
    some (xs.take offset ++ value ++ xs.drop (offset + value.length))
  else none

@[simp] theorem clamped_length (xs : Octets) (offset count : Nat) :
    (clamped xs offset count).length = min count (xs.length - offset) := by
  simp [clamped]

@[simp] theorem padded_length (xs : Octets) (offset count : Nat) :
    (padded xs offset count).length = count := by
  simp [padded, Bytes.eval]

theorem strict_exact {xs result : Octets} {offset count : Nat}
    (h : strict xs offset count = some result) :
    InRange xs offset count ∧ result = clamped xs offset count ∧ result.length = count := by
  unfold strict at h
  split at h
  · rename_i bound
    cases h
    exact ⟨bound, rfl, by rw [clamped_length, Nat.min_eq_left bound.2]⟩
  · contradiction

@[simp] theorem strict_zero_iff (xs : Octets) (offset : Nat) :
    strict xs offset 0 = some [] ↔ offset ≤ xs.length := by
  simp [strict, InRange, clamped]

theorem replace_exact {xs result value : Octets} {offset : Nat}
    (h : replace xs offset value = some result) :
    InRange xs offset value.length ∧
    result = xs.take offset ++ value ++ xs.drop (offset + value.length) ∧
    result.length = xs.length := by
  unfold replace at h
  split at h
  · rename_i bound
    cases h
    refine ⟨bound, rfl, ?_⟩
    simp only [List.length_append, List.length_take, List.length_drop, Nat.min_eq_left bound.1]
    unfold InRange at bound
    omega
  · contradiction

theorem replace_empty (xs : Octets) (offset : Nat) (h : offset ≤ xs.length) :
    replace xs offset [] = some xs := by
  simp [replace, InRange, h]

/-- Copy the old source range before writing any destination byte. -/
def snapshotCopy (xs : Octets) (src dst count : Nat) : Option Octets := do
  let snapshot ← strict xs src count
  replace xs dst snapshot

/-- A byte builder has a local, evolving value. Its only primitives are an
    explicit append, a bounded overwrite, and a read of the current buffer.
    The frozen output is an ordinary persistent Lean list. -/
inductive Edit where
  | append (value : Octets)
  | overwrite (offset : Nat) (value : Octets)
  | copy (src dst count : Nat)
  deriving Repr, DecidableEq

def Edit.apply (xs : Octets) : Edit → Option Octets
  | .append value => some (xs ++ value)
  | .overwrite offset value => replace xs offset value
  | .copy src dst count => snapshotCopy xs src dst count

def build (initial : Octets) (edits : List Edit) : Option Octets :=
  edits.foldlM Edit.apply initial

theorem build_append (xs : Octets) (first later : List Edit) :
    build xs (first ++ later) = (build xs first).bind (fun frozen => build frozen later) := by
  simp [build, List.foldlM_append]

/-- The source of every one-byte read refers to the *current* builder.
    This differs from a single overlapping snapshot copy. -/
def copyForward (xs : Octets) (src dst count : Nat) : Option Octets :=
  build xs ((List.range count).map fun i => .copy (src+i) (dst+i) 1)

theorem overlapping_copies_differ :
    snapshotCopy [1,2,3,4] 0 1 3 = some [1,1,2,3] ∧
    copyForward [1,2,3,4] 0 1 3 = some [1,1,1,1] := by decide

end Octets
end EvmLang
