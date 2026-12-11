import Std

namespace EvmLang

/-- The closed bytes fragment has no implicit memory source. Offsets and
    lengths are naturals; the second constructor right-pads its immutable input. -/
inductive Bytes where
  | literal (data : List UInt8)
  | padded (data : List UInt8) (offset size : Nat)
  deriving Repr, DecidableEq

def Bytes.eval : Bytes → List UInt8
  | .literal bytes => bytes
  | .padded bytes offset size => (List.range size).map fun i => bytes[offset+i]?.getD 0

inductive Exit where
  | stop | returned (value : Bytes) | reverted (value : Bytes)
  deriving Repr, DecidableEq

/-- Each charge is a distinct checkpoint in dynamic evaluation order.
    The terminal charge and action occupy the same checkpoint. -/
inductive Program where
  | charge (cost : Nat) (next : Program)
  | finish (cost : Nat) (exit : Exit)
  deriving Repr, DecidableEq

def Program.steps : Program → Nat
  | .charge _ next => next.steps + 1
  | .finish .. => 1

end EvmLang
