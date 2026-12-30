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
  | .returnRange .. | .accountRange .. => none
  | .fixed n => some (n,words)
  | .amount n => return (← n.resolve env,words)
  | .branch x yes no => do
    let some (.boolean b) := env.lookup x | none
    return ((if b then yes else no),words)
  | .exponent base power => do
    let n ← power.resolve env
    guard (n < UInt256.size)
    return (base + Gas.expByteCost .Osaka (.ofNat n),words)
  | .ranges base first second size rate => do
    let a ← first.resolve env
    let b ← second.resolve env
    let n ← size.resolve env
    let touched := MachineState.activeWordsAfter words a n
    let next := MachineState.activeWordsAfter touched b n
    guard (next < UInt256.size)
    return (base + (MachineState.memCost next - MachineState.memCost words) + rate * ((n+31)/32), next)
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

/-- Bounds and cold access pricing depend on the message context. Bounds
    are checked after the base-cost test, before expansion or copying. A
    failed check retains the gas at the start of the atomic operation. -/
private def contextual (env : Locals) (s : State) : Fee → Option State
  | .returnRange base dst source n rate => do
    let off ← source.resolve env
    let size ← n.resolve env
    let (fee,words) ← (Fee.memory base dst n rate).quote env s.activeWords.toNat
    if base ≤ s.gasAvailable ∧ off + size > s.returnData.size then
      return {s with halt := .Exception .InvalidMemoryAccess}
    return pay s fee words
  | .accountRange base owner dst n rate => do
    let address := AccountAddress.ofUInt256 (.ofNat (← owner.resolve env))
    let (fee,words) ← (Fee.memory base dst n rate).quote env s.activeWords.toNat
    return pay s (fee + Gas.accountColdSurcharge s address) words
  | _ => none

def charge (env : Locals) (s : State) (f : Fee) : Option State :=
  match f.quote env s.activeWords.toNat with
  | some (cost,words) => some (pay s cost words)
  | none => contextual env s f

theorem charge_of_quote {env} {s : State} {f cost words}
    (q : Fee.quote env s.activeWords.toNat f = some (cost,words)) :
    charge env s f = some (pay s cost words) := by rw [charge,q]

theorem charge_returnRange {env} {s : State} {base dst source n rate p off size}
    (d : Operand.resolve env dst = some p) (i : Operand.resolve env source = some off)
    (l : Operand.resolve env n = some size)
    (fits : MachineState.activeWordsAfter s.activeWords.toNat p size < UInt256.size) :
    charge env s (.returnRange base dst source n rate) =
      some (if base ≤ s.gasAvailable ∧ off + size > s.returnData.size then
        {s with halt := .Exception .InvalidMemoryAccess}
      else pay s (base + MachineState.memExpansionDelta s.activeWords.toNat p size + rate * ((size+31)/32))
        (MachineState.activeWordsAfter s.activeWords.toNat p size)) := by
  simp [charge,Fee.quote,contextual,d,i,l,fits,guard]
  split <;> rfl

theorem charge_accountRange {env} {s : State} {base owner dst n rate} {addr : UInt256} {p size}
    (a : Operand.resolve env owner = some addr.toNat)
    (d : Operand.resolve env dst = some p) (l : Operand.resolve env n = some size)
    (fits : MachineState.activeWordsAfter s.activeWords.toNat p size < UInt256.size) :
    charge env s (.accountRange base owner dst n rate) =
      some (pay s (base + MachineState.memExpansionDelta s.activeWords.toNat p size + rate * ((size+31)/32)
         + Gas.accountColdSurcharge s (AccountAddress.ofUInt256 addr))
        (MachineState.activeWordsAfter s.activeWords.toNat p size)) := by
  have exactAddr : UInt256.ofNat addr.toNat = addr := by unfold UInt256.ofNat UInt256.toNat; simp
  simp [charge,Fee.quote,contextual,a,d,l,fits,guard,exactAddr]

theorem charge_world {env s f t} (h : charge env s f = some t) :
    snapshot t = snapshot s := by
  unfold charge at h
  cases hx : Fee.quote env s.activeWords.toNat f with
  | some p =>
    rcases p with ⟨cost,words⟩
    simp [hx] at h
    subst t
    exact pay_world s cost words
  | none =>
    simp only [hx] at h
    cases f <;> try contradiction
    case returnRange base dst source n rate =>
      cases off : source.resolve env <;> simp [contextual,off] at h
      cases size : n.resolve env <;> simp [size] at h
      cases quoted : (Fee.memory base dst n rate).quote env s.activeWords.toNat <;> simp [quoted] at h
      split at h <;> simp at h <;> subst t
      · rfl
      · exact pay_world ..
    case accountRange base owner dst n rate =>
      cases a : owner.resolve env <;> simp [contextual,a] at h
      cases quoted : (Fee.memory base dst n rate).quote env s.activeWords.toNat <;> simp [quoted] at h
      subst t; exact pay_world ..

end EvmLang.High
