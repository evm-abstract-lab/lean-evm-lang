import EvmLang.Layout
import EvmLang.Semantics
import EvmLang.Text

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
  | number | boolean | bytes | length | reply | unit
  deriving Repr, DecidableEq, BEq

def ScalarKind : Scalar → Kind
  | .uint _ | .sint _ => .number
  | .boolean _ => .boolean
  | .bytes _ => .bytes
  | .length _ => .length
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

/-- Numeric suffixes give every immutable binding an unambiguous name xN.
    A missing tuple name is an explicit wildcard, still consuming a field. -/
inductive Expr where
  | literal (v : Scalar)
  | localVar (name : Nat)
  | binding (names : List (Option Nat)) (value body : Expr)
  | branch (cond yes no : Expr)
  | andThen (a b : Expr)
  | orElse (a b : Expr)
  | call (op : Op) (args : List Expr)
  deriving Repr

abbrev Scope (α : Type) := List (Nat × α)

private def extend {α : Type} (scope : Scope α) (names : List (Option Nat)) (vs : List α) :
    Option (Scope α) := do
  guard (names.length == vs.length && decide (names.filterMap id).Nodup)
  let new := (names.zip vs).filterMap fun (k,v) => k.map (·,v)
  return new ++ scope

private def single {α : Type} : List α → Option α
  | [v] => some v
  | _ => none

-- Traversing the expression and its argument list with explicit structural
-- recursion keeps concrete evaluations reducible by Lean's kernel. Nested
-- mapM would instead elaborate to a well-founded accessibility proof.
mutual

/-- Static scope and kind checking visits both arms. A branch with a missing
    name or malformed bit layout is invalid even if it would never execute. -/
def Expr.infer (scope : Scope Kind) : Expr → Option (List Kind)
  | .literal v => some [ScalarKind v]
  | .localVar name => return [← scope.lookup name]
  | .binding names value body => do
    let vs ← value.infer scope
    let nested ← extend scope names vs
    body.infer nested
  | .branch cond yes no => do
    guard ((← cond.infer scope) == [.boolean])
    let a ← yes.infer scope
    let b ← no.infer scope
    guard (a == b)
    return a
  | .andThen a b | .orElse a b => do
    guard ((← a.infer scope) == [.boolean])
    guard ((← b.infer scope) == [.boolean])
    return [.boolean]
  | .call op args => do
    let (input, output) ← op.signature
    let kinds ← inferArgs scope args
    guard (input == kinds)
    return output
termination_by structural e => e

private def inferArgs (scope : Scope Kind) : List Expr → Option (List Kind)
  | [] => some []
  | expr::rest => do
    let kind ← single (← expr.infer scope)
    return kind :: (← inferArgs scope rest)
termination_by structural args => args

end

/-- The optional tool budget bounds materialized bytes across the complete
    value computation. It is independent of the EVM's entry gas, arithmetic,
    and range semantics. An uncapped evaluation uses `none` as its state. -/
private abbrev Meter := StateT (Option Nat) Option

private def reserve (count : Nat) : Meter Unit
  | none => some ((), none)
  | some remaining =>
    if count ≤ remaining then some ((), some (remaining-count)) else none

private def allocation (op : Op) (vs : List Scalar) : Nat :=
  match op, vs with
  | .padded, [.bytes _, _, count] => (count.numeric.map UInt256.toNat).getD 0
  | .concat, [.bytes a, .bytes b] => a.length + b.length
  | .slice, [.bytes xs, _, _] | .clamped, [.bytes xs, _, _]
  | .replace, [.bytes xs, _, _] | .unpackBytes _, [.bytes xs] => xs.length
  | .packBytes fs, _ =>
    ((fs.map Field.width).sum / 8) +
      (vs.map (fun v => match v with | .bytes xs => xs.length | _ => 0)).sum
  | _, _ => 0

private def liftValue {α : Type} (value : Option α) : Meter α :=
  fun state => value.map (·, state)

mutual

/-- Evaluate both strict operands left-to-right. A short-circuited operand
    creates no values and consumes no compiler materialization budget. -/
private def Expr.evalM (scope : Scope Scalar) : Expr → Meter (List Scalar)
  | .literal v => do
    if let .bytes xs := v then reserve xs.length
    return [v]
  | .localVar name => return [← liftValue (scope.lookup name)]
  | .binding names value body => do
    let vs ← value.evalM scope
    let nested ← liftValue (extend scope names vs)
    body.evalM nested
  | .branch cond yes no => do
    let [.boolean test] ← cond.evalM scope | liftValue none
    if test then yes.evalM scope else no.evalM scope
  | .andThen a b => do
    let [.boolean test] ← a.evalM scope | liftValue none
    if test then b.evalM scope else pure [.boolean false]
  | .orElse a b => do
    let [.boolean test] ← a.evalM scope | liftValue none
    if test then pure [.boolean true] else b.evalM scope
  | .call op args => do
    let vs ← evalArgs scope args
    reserve (allocation op vs)
    liftValue (op.eval vs)
termination_by structural e => e

private def evalArgs (scope : Scope Scalar) : List Expr → Meter (List Scalar)
  | [] => pure []
  | expr::rest => do
    let v ← liftValue (single (← expr.evalM scope))
    return v :: (← evalArgs scope rest)
termination_by structural args => args

end

/-- The reference evaluator has no artificial length bound. Use
    `Pure.parseWhole` for externally supplied expression documents. -/
def Expr.eval (scope : Scope Scalar) (e : Expr) : Option (List Scalar) :=
  (e.evalM scope).run' none

def Expr.closedWith (e : Expr) (budget : Option Nat) : Option (List Scalar) := do
  let kind ← e.infer []
  let result ← (e.evalM []).run' budget
  guard (kind == result.map ScalarKind)
  return result

def Expr.closed (e : Expr) : Option (List Scalar) := e.closedWith none

/-- An expression document evaluates to a closed immutable value and follows
    a separate, explicit resource plan. Its lowering never charges for a
    compiler-created temporary. Version 1 remains the base-certified format. -/
structure Document where
  charges : List Nat
  terminalCost : Nat
  revert : Bool
  result : Expr
  deriving Repr

def Document.lower (d : Document) : Option Program := do
  let [.bytes data] ← d.result.closed | none
  let exit := if d.revert then Exit.reverted (.literal data) else Exit.returned (.literal data)
  return d.charges.foldr Program.charge (.finish d.terminalCost exit)

def Document.run (d : Document) (entry : Entry) : Option (List Mark) := do
  return (← d.lower).run entry

/-- Every successfully elaborated document produces a canonical version 1
    text whose meaning is independent of the document, HIR and source code. -/
theorem Document.lower_correct {d : Document} {p : Program} (ok : d.lower = some p) :
    parseWhole (pretty p) = some p ∧ ∀ entry, d.run entry = some (p.run entry) := by
  exact ⟨parse_pretty p, fun entry => by simp [Document.run, ok]⟩

end EvmLang.Pure
