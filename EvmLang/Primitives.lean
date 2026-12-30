import EvmLang.Layout
import EvmLang.Hex

namespace EvmLang.Pure
open EvmSemantics

/-- Every primitive below denotes an operation on values. None reads EVM
    storage, invokes another frame, or charges for a source-free abstraction. -/
inductive Op where
  | add | sub | mul | div | mod | addmod | mulmod | exp
  | bitAnd | bitOr | bitXor | bitNot | shl | shr | byteAt | clz
  | sdiv | smod | sar | slt | sgt | signextend
  | equal | ne | lt | gt
  | concat | slice | padded | clamped | replace
  | packBits (fields : List Field) | unpackBits (fields : List Field)
  | packBytes (fields : List Field) | unpackBytes (fields : List Field)
  deriving Repr, DecidableEq

inductive Kind where
  | number | boolean | bytes | length | view | reply | unit
  deriving Repr, DecidableEq, BEq

def ScalarKind : Scalar → Kind
  | .uint _ | .sint _ => .number
  | .boolean _ => .boolean
  | .bytes _ => .bytes
  | .length _ => .length
  | .view .. => .view
  | .reply .. => .reply
  | .unit => .unit

def fieldKind : Field → Kind
  | .fixed _ | .tail => .bytes
  | .boolean => .boolean
  | _ => .number

/-- The result list is a tuple. Scalar expressions have one component.
    Layout arity is checked before evaluating either arm of a conditional. -/
def Op.signature : Op → Option (List Kind × List Kind)
  | .bitNot | .clz => some ([.number], [.number])
  | .addmod | .mulmod => some ([.number, .number, .number], [.number])
  | .equal | .ne | .lt | .gt => some ([.number, .number], [.boolean])
  | .concat => some ([.bytes, .bytes], [.bytes])
  | .slice | .padded | .clamped => some ([.bytes, .number, .number], [.bytes])
  | .replace => some ([.bytes, .number, .bytes], [.bytes])
  | .packBits fs => if Layout.validBits fs then some (fs.map fieldKind, [.number]) else none
  | .unpackBits fs => if Layout.validBits fs then some ([.number], fs.map fieldKind) else none
  | .packBytes fs => if Layout.validBytes fs then some (fs.map fieldKind, [.bytes]) else none
  | .unpackBytes fs => if Layout.validBytes fs then some ([.bytes], fs.map fieldKind) else none
  | _ => some ([.number, .number], [.number])

/-- Signed primitives use the explicit EVM operand order. Infix shifts use
    the conventional `value << shift`, whereas `evm.sar(shift, value)` takes
    the shift count first. ADDMOD and MULMOD use the full intermediate. -/
private def binary (a b : UInt256) : Op → Option Scalar
  | .add => some (.uint (a + b))
  | .sub => some (.uint (a - b))
  | .mul => some (.uint (a * b))
  | .div => some (.uint (a / b))
  | .mod => some (.uint (a % b))
  | .exp => some (.uint (UInt256.expFast a b))
  | .bitAnd => some (.uint (a &&& b))
  | .bitOr => some (.uint (a ||| b))
  | .bitXor => some (.uint (a ^^^ b))
  | .shl => some (.uint (UInt256.shiftLeft a b))
  | .shr => some (.uint (UInt256.shiftRight a b))
  | .byteAt => some (.uint (UInt256.byteAt a b))
  | .sdiv => some (.uint (UInt256.sdiv a b))
  | .smod => some (.uint (UInt256.smod a b))
  | .sar => some (.uint (UInt256.sar b a))
  | .slt => some (.uint (UInt256.slt a b))
  | .sgt => some (.uint (UInt256.sgt a b))
  | .signextend => some (.uint (UInt256.signExtend a b))
  | .equal => some (.boolean (a == b))
  | .ne => some (.boolean (a != b))
  | .lt => some (.boolean (decide (a < b)))
  | .gt => some (.boolean (decide (a > b)))
  | _ => none

def Op.eval (op : Op) (vs : List Scalar) : Option (List Scalar) := do
  let (input, _) ← op.signature
  guard (input == vs.map ScalarKind)
  match op, vs with
  | .packBits fields, _ => return [.uint (← Layout.packBits fields vs)]
  | .unpackBits fields, [value] => Layout.unpackBits fields (← value.numeric)
  | .packBytes fields, _ => return [.bytes (← Layout.packBytes fields vs)]
  | .unpackBytes fields, [.bytes xs] => Layout.unpackBytes fields xs
  | .concat, [.bytes xs, .bytes ys] => return [.bytes (xs ++ ys)]
  | .slice, [.bytes xs, p, n] =>
    return [.bytes (← Octets.strict xs (← p.numeric).toNat (← n.numeric).toNat)]
  | .padded, [.bytes xs, p, n] =>
    return [.bytes (Octets.padded xs (← p.numeric).toNat (← n.numeric).toNat)]
  | .clamped, [.bytes xs, p, n] =>
    return [.bytes (Octets.clamped xs (← p.numeric).toNat (← n.numeric).toNat)]
  | .replace, [.bytes xs, p, .bytes ys] =>
    return [.bytes (← Octets.replace xs (← p.numeric).toNat ys)]
  | .bitNot, [a] => return [.uint (~~~(← a.numeric))]
  | .clz, [a] => return [.uint (UInt256.clz (← a.numeric))]
  | .addmod, [a,b,n] => return [.uint (UInt256.addMod (← a.numeric) (← b.numeric) (← n.numeric))]
  | .mulmod, [a,b,n] => return [.uint (UInt256.mulMod (← a.numeric) (← b.numeric) (← n.numeric))]
  | _, [a,b] => return [← binary (← a.numeric) (← b.numeric) op]
  | _, _ => none


end EvmLang.Pure
