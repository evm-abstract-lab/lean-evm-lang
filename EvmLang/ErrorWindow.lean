import EvmSemantics.Machine.MachineState

/-!
Pure projections of the ABI Error(string) layout. The caller supplies
the old bytes, the base, the message bytes and the requested interval.
Addresses of distinct fields use word addition. Once a write begins,
its bytes occupy consecutive natural positions.
-/
namespace EvmLang.High.ErrorWindow
open EvmSemantics

structure Patch where
  offset : Nat
  bytes : ByteArray

/-- The selector was written as a left-aligned EVM word. Its trailing
    zeros can be visible when a later field address wraps. In copy mode,
    no write clears the bytes between the message and its padded end. -/
def patches (copied : Bool) (message : ByteArray) : List Patch :=
  let word (x : UInt256) := Data.Bytes.natToBytesPadded x.toNat 32
  let header : List Patch := [⟨0,⟨#[8,195,121,160] ++ Array.replicate 28 0⟩⟩,
    ⟨4,word 32⟩,⟨36,word (.ofNat message.size)⟩]
  header ++ if copied then [⟨68,message⟩] else
    (List.range ((message.size+31)/32)).map fun j =>
      ⟨68+32*j,MachineState.readPadded message (32*j) 32⟩

def newest (base : UInt256) (address : Nat) (writes : List Patch) : Option UInt8 :=
  writes.foldr (fun w hit => hit.orElse fun _ =>
    let start := (UInt256.add base (UInt256.ofNat w.offset)).toNat
    if start ≤ address ∧ address < start+w.bytes.size then some (w.bytes[address-start]?.getD 0)
    else none) none

/-- Allocate just the output bytes and the short list of fields, even for
    a base close to the largest word. Uncovered bytes use the old image. -/
def project (copied : Bool) (before : ByteArray) (base : UInt256) (message : ByteArray)
    (start count : Nat) : ByteArray :=
  let writes := patches copied message
  ⟨Array.ofFn fun i : Fin count =>
    (newest base (start+i.val) writes).getD (before[start+i.val]?.getD 0)⟩

end EvmLang.High.ErrorWindow
