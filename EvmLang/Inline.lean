import EvmLang.Declarations
import Std.Data.HashMap

/-!
Single-use expression joining for the structured language. The census uses
lexical binder identities, since two arms may independently introduce x7.
A definition remains an evaluated binding in the canonical program. Only
the display of an immediately consumed value can move to its use. A
sole-input decoder may wrap a storage read in place. Calls and gas
observations always keep their own bindings.
-/
namespace EvmLang.High.Inline

private abbrev Env := Std.HashMap Nat Nat

structure Info where
  name : Option Nat := none
  count : Nat := 0
  deriving Inhabited

private abbrev Census := Array Info

private def count (env : Env) (out : Census) (n : Nat) : Census :=
  match env[n]? with
  | some id => out.modify id (fun i => {i with count := i.count+1})
  | none => out

/- A small syntactic budget prevents nested reconstruction from turning a
    page of short expressions into one unbounded line. String literals and
    every control and assignment form terminate a run of candidates. -/
mutual
private def weight : Expr → Nat
  | .var _ | .buffer => 1
  | .literal (.uint u) => if u.toNat < 65536 then 1 else 8
  | .meter _ e => weight e
  | .apply name fields args =>
    if (pureTypes name fields).isSome ||
        ["evm.caller","evm.address","evm.origin","evm.timestamp","evm.callvalue",
         "evm.calldatasize","evm.calldataload","evm.returndatasize","abi.head",
         "abi.field","abi.element","evm.chainid","evm.number"].contains name then
      1 + fields.length + weights args
    else 100
  | _ => 100
termination_by structural e => e

private def weights : List Expr → Nat
  | [] => 0
  | x::xs => weight x + weights xs
termination_by structural xs => xs
end

/- Only a straight-line operand, including the condition of a guard,
    can receive an expression. A subsequent arm, loop or later statement
    can never receive a binding from before a control transfer. -/
mutual
private def operand (n : Nat) : Expr → Bool
  | .var id => id == n
  | .meter _ e => operand n e
  | .apply _ _ args => operands n args
  | _ => false
termination_by structural e => e

private def operands (n : Nat) : List Expr → Bool
  | [] => false
  | a::as => operand n a || (weight a < 100 && operands n as)
termination_by structural xs => xs
end

private def focus (n : Nat) : Expr → Bool
  | .meter _ e => focus n e
  | .branch c _ _ => operand n c
  | .setBuffer e => operand n e
  | e => operand n e

private def first (n : Nat) : Expr → Bool
  | .seq a _ | .bind _ _ a _ => focus n a
  | e => focus n e

private def bare : Expr → Expr
  | .meter _ e => bare e
  | e => e

/-- Permit one effectful spelling only at the root of its immediate pure
    decoder. This keeps both SLOAD occurrences and their separate charges. -/
private def storageDecode (n : Nat) (v body : Expr) : Bool :=
  match bare v,body with
  | .apply "evm.sload" [] [a],.bind _ _ value _ =>
    match bare value with
    | .apply "storage.bytes_length" [] [.var i] => n == i && weight a ≤ 8
    | _ => false
  | _,_ => false

mutual
private def scan (env : Env) (out : Census) : Expr → Census
  | .var n => count env out n
  | .assign n v => scan env (count env out n) v
  | .meter _ v | .setBuffer v | .loop _ v | .exitLoop v => scan env out v
  | .seq a b | .andThen a b | .orElse a b | .whileDo a b => scan env (scan env out a) b
  | .forIn n a b | .builder n a b => scan (env.erase n) (scan env out a) b
  | .bind writable names v body =>
    let name := match names with
      | [some n] => if !writable && ((weight v ≤ 9 && first n body) || storageDecode n v body) then some n else none
      | _ => none
    let i := out.size
    let env' := match name with
      | some n => env.insert n i
      | none => (names.filterMap id).foldl (·.erase ·) env
    scan env' (scan env (out.push {name}) v) body
  | .branch c a b => scan env (scan env (scan env out c) a) b
  | .tuple xs | .apply _ _ xs | .invoke _ xs => scanList env out xs
  | _ => out
termination_by structural e => e

private def scanList (env : Env) (out : Census) : List Expr → Census
  | [] => out
  | e::es => scanList env (scan env out e) es
termination_by structural xs => xs
end

/-- One entry per binder in syntax order, including in declarations.
    Fee references are evaluated against the original lexical environment. -/
def candidates (d : Document) : Array Info :=
  scan {} (d.functions.foldl (fun out f => scan {} out f.body) #[]) d.body

end EvmLang.High.Inline
