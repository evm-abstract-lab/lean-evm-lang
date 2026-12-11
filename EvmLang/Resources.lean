import EvmLang.High
import EvmLang.Events

namespace EvmLang.High
open EvmSemantics EVM

/-- The head is the innermost binding. Dropping a scope does not undo a
    write through a mutable name in the enclosing scope. -/
abbrev Locals := List (Nat × Scalar)

def Operand.resolve (env : Locals) : Operand → Option Nat
  | .const n => some n
  | .var x => do
    let v ← env.lookup x
    if let .length n := v then return n
    return (← v.numeric).toNat

/-- Cost and high-water mark are computed together, *before* committing
    either update. Offsets and word counts use unbounded natural arithmetic. -/
def Fee.quote (env : Locals) (words : Nat) : Fee → Option (Nat × Nat)
  | .fixed n => some (n,words)
  | .amount n => return (← n.resolve env,words)
  | .branch x yes no => do
    let some (.boolean b) := env.lookup x | none
    return ((if b then yes else no),words)
  | .exponent base power => do
    let n ← power.resolve env
    guard (n < UInt256.size)
    return (base + Gas.expByteCost .Osaka (.ofNat n),words)
  | .memory base off size rate => do
    let o ← off.resolve env
    let n ← size.resolve env
    let next := MachineState.activeWordsAfter words o n
    guard (next < UInt256.size)
    return (base + MachineState.memExpansionDelta words o n + rate * ((n+31)/32), next)

/-- A failed payment preserves the pre-checkpoint gas, as in the pinned
    reference frame. The outer frame applies rollback and child refund rules. -/
def pay (s : State) (cost words : Nat) : State :=
  if cost ≤ s.gasAvailable then
    {s with gasAvailable := s.gasAvailable - cost, activeWords := .ofNat words}
  else {s with halt := .Exception .OutOfGas}

theorem pay_world (s : State) (cost words : Nat) : snapshot (pay s cost words) = snapshot s := by
  unfold pay
  split <;> rfl

theorem pay_insufficient {s : State} {cost words : Nat} (h : s.gasAvailable < cost) :
    pay s cost words = {s with halt := .Exception .OutOfGas} := by
  simp [pay, Nat.not_le_of_lt h]

theorem pay_sufficient {s : State} {cost words : Nat} (h : cost ≤ s.gasAvailable) :
    (pay s cost words).gasAvailable + cost = s.gasAvailable ∧
    (pay s cost words).halt = s.halt := by
  simp [pay,h]

/-- Even on paths which return the same value, the first failed checkpoint
    is observable. Folding a schedule to its sum is not a language rule. -/
def charge (env : Locals) (s : State) (f : Fee) : Option State := do
  let (cost,words) ← f.quote env s.activeWords.toNat
  return pay s cost words

theorem charge_world {env s f t} (h : charge env s f = some t) :
    snapshot t = snapshot s := by
  unfold charge at h
  cases hx : Fee.quote env s.activeWords.toNat f with
  | none => simp [hx] at h
  | some p =>
    rcases p with ⟨cost,words⟩
    simp [hx] at h
    subst t
    exact pay_world s cost words

end EvmLang.High
