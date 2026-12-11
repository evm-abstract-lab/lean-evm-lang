import EvmLang.Syntax
import EvmSemantics.EVM.State
import EvmSemantics.EVM.Precompile

namespace EvmLang

open EvmSemantics EVM

/-- Observations after an ordered checkpoint. The final event gives the raw
    frame result and remaining gas in the pinned frame model. -/
structure Mark where
  gas : Nat
  halt : HaltKind
  data : ByteArray := .empty

def Exit.mark (gas : Nat) : Exit → Mark
  | .stop => ⟨gas,.Success,.empty⟩
  | .returned b => ⟨gas,.Returned,⟨b.eval.toArray⟩⟩
  | .reverted b => ⟨gas,.Reverted,⟨b.eval.toArray⟩⟩

def outOfGas (gas : Nat) : Mark := ⟨gas,.Exception .OutOfGas,.empty⟩

/-- Failed checks in ordinary code retain the pre-checkpoint gas in the
    reference frame state. No subsequent command executes on that path. -/
def Program.ordinary : Program → Nat → List Mark
  | .charge cost next, gas =>
    if cost ≤ gas then ⟨gas-cost,.Running,.empty⟩ :: next.ordinary (gas-cost) else [outOfGas gas]
  | .finish cost action, gas =>
    if cost ≤ gas then [action.mark (gas-cost)] else [outOfGas gas]

/-- Fixed Osaka message-entry behavior includes configured precompiles.
    The high interpreter never receives the original code or a HIR program. -/
structure Entry where
  config : PrecompileConfig
  codeAddress : AccountAddress
  calldata : ByteArray
  gas : Nat

def Program.run (p : Program) (entry : Entry) : List Mark :=
  if active : Precompile.isPrecompileWithConfig entry.config .Osaka entry.codeAddress then
    match Precompile.runWithConfig entry.config .Osaka entry.codeAddress entry.calldata entry.gas active with
    | .success out used => [⟨entry.gas-used,.Returned,out⟩]
    | .outOfGas => [outOfGas 0]
  else p.ordinary entry.gas

end EvmLang
