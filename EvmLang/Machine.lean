import EvmLang.Resources
import EvmLang.Native
import EvmLang.Declarations

/-!
An explicit continuation machine. Structural transitions do not pay EVM
gas. Native effects and the ordered attributes on executed nodes do.
There is no fuel parameter in the transition relation. Running out of a
test harness's step budget cannot become an exceptional halt.
-/
namespace EvmLang.High
open EvmSemantics EVM

/-- An invocation is the entire world and message context, with no HIR or
    external program argument. The environment's code field is overwritten. -/
structure Input where
  environment : ExecutionEnv
  accounts : AccountMap
  substate : Substate
  gas : Nat

def Input.start (input : Input) (code : Octets) : State :=
  { toMachineState :=
      { gasAvailable := input.gas, activeWords := 0, memory := .empty,
        returnData := .empty, hReturn := .empty }
    accountMap := input.accounts, substate := input.substate
    executionEnv := {input.environment with fork := .Osaka, code := ⟨code.toArray⟩}
    pc := 0, stack := [], execLength := 0, halt := .Running }

inductive Target where
  | tuple
  | prim (name : String) (fields : List Field)
  | fn (name : Nat)

inductive Iteration where
  | repeatBody (body : Expr)
  | range (name index limit : Nat) (body : Expr)

inductive Control where
  | start (body : Expr)
  | eval (e : Expr)
  | values (vs : List Scalar)
  | args (t : Target) (rev : List Scalar) (rest : List Expr)
  | runLoop (mode : Iteration)
  | transfer (result : Option (List Scalar))
  | child (name : String)

inductive Kont where
  | bind (names : List (Option Nat)) (body : Expr)
  | assign (name : Nat)
  | pop (count : Nat)
  | setBuffer
  | next (e : Expr)
  | choose (yes no : Expr)
  | collect (t : Target) (rev : List Scalar) (rest : List Expr)
  | restore (env : Locals)
  | boundary (more : Iteration)
  | leave
  | range (name : Nat) (body : Expr)
  | build (name : Nat) (body : Expr)
  | freeze (name : Nat)

structure Machine where
  evm : State
  control : Control
  locals : Locals := []
  stack : List Kont := []

def Document.start (d : Document) (input : Input) : Machine :=
  { evm := input.start d.code, control := .start d.body }

def Machine.done (m : Machine) : Bool := m.evm.isDone

private def replaceLocal (name : Nat) (v : Scalar) : Locals → Option Locals
  | [] => none
  | (k,old)::tail =>
    if name == k then some ((k,v)::tail)
    else return (k,old)::(← replaceLocal name v tail)

private def Machine.resume (m : Machine) (c : Control) :=
  {m with control := c}

private def Machine.push (m : Machine) (k : Kont) (e : Expr) :=
  {m with stack := k::m.stack, control := .eval e}

abbrev Transition := Option (Machine × List Event)

private def silent (m : Machine) : Transition := some (m,[])

def afterNative (m : Machine) (name : String)
    (answer : Option (State × List Scalar × List Event)) : Transition := do
  let (s,values,events) ← answer
  let c := if s.callStack.isEmpty then Control.values values else .child name
  return ({m with evm := s, control := c},events)

private def applyTarget (d : Document) (m : Machine) (t : Target)
    (vs : List Scalar) : Transition := do
  match t with
  | .tuple => silent (m.resume (.values vs))
  | .prim name fields =>
    match pureTypes name fields with
    | some _ => silent (m.resume (.values (← pureValues name fields vs)))
    | none =>
      guard fields.isEmpty
      afterNative m name (native name vs m.evm)
  | .fn n =>
    let f ← d.functions.find? (·.name == n)
    guard (f.params.length == vs.length)
    let env := (f.params.map Prod.fst).zip vs
    -- Both the caller's locals and its continuation survive this call.
    -- The callee can only see its own formal parameters.
    silent {m.push (.restore m.locals) f.body with locals := env}

private def beginExpr (m : Machine) (e : Expr) : Transition := do
  match e with
  | .literal v => silent (m.resume (.values [v]))
  | .var n => silent (m.resume (.values [← m.locals.lookup n]))
  | .buffer => silent (m.resume (.values [.bytes m.evm.memory.data.toList]))
  | .setBuffer e => silent (m.push .setBuffer e)
  | .bind _ ns v body => silent (m.push (.bind ns body) v)
  | .assign n v => silent (m.push (.assign n) v)
  | .seq a b => silent (m.push (.next b) a)
  | .tuple es => silent (m.resume (.args .tuple [] es))
  | .branch c a b => silent (m.push (.choose a b) c)
  | .andThen a b => silent (m.push (.choose b (.literal (.boolean false))) a)
  | .orElse a b => silent (m.push (.choose (.literal (.boolean true)) b) a)
  | .loop _ body => silent (m.resume (.runLoop (.repeatBody body)))
  | .whileDo c body =>
    let loopBody := Expr.branch c body (.exitLoop (.literal .unit))
    silent (m.resume (.runLoop (.repeatBody loopBody)))
  | .forIn n count body => silent (m.push (.range n body) count)
  | .exitLoop value => silent (m.push .leave value)
  | .nextIter => silent (m.resume (.transfer none))
  | .builder n init body => silent (m.push (.build n body) init)
  | .invoke n es => silent (m.resume (.args (.fn n) [] es))
  | .apply n fs es => silent (m.resume (.args (.prim n fs) [] es))
  | .meter [] body => silent (m.resume (.eval body))
  | .meter (f::fs) body =>
    let t ← charge m.locals m.evm f
    return ({m with evm := t, control := .eval (.meter fs body)},observeExit t)

private def deliver (m : Machine) (k : Kont) (vs : List Scalar) : Transition := do
  match k with
  | .bind ns body =>
    let vs := match ns,vs with
      | [_],[.boolean ok,.bytes data] => [Scalar.reply ok data]
      | _,_ => vs
    guard (ns.length == vs.length)
    let locals := (ns.zip vs).filterMap fun (key,v) => key.map (·,v)
    silent {m.push (.pop locals.length) body with locals := locals ++ m.locals}
  | .assign n =>
    let [v] := vs | none
    silent {m with locals := ← replaceLocal n v m.locals, control := .values [.unit]}
  | .pop n => silent {m with locals := m.locals.drop n, control := .values vs}
  | .setBuffer =>
    let [.bytes data] := vs | none
    silent {m with evm := {m.evm with memory := ⟨data.toArray⟩}, control := .values [.unit]}
  | .next e => silent (m.resume (.eval e))
  | .choose yes no =>
    let [.boolean b] := vs | none
    silent (m.resume (.eval (if b then yes else no)))
  | .collect t rev rest =>
    let [v] := vs | none
    silent (m.resume (.args t (v::rev) rest))
  | .restore saved => silent {m with locals := saved, control := .values vs}
  | .boundary mode => silent (m.resume (.runLoop mode))
  | .leave => silent (m.resume (.transfer (some vs)))
  | .range name body =>
    let [v] := vs | none
    let n := (← v.numeric).toNat
    silent (m.resume (.runLoop (.range name 0 n body)))
  | .build name body =>
    let [.bytes xs] := vs | none
    silent {m.push (.freeze name) body with locals := (name,.bytes xs)::m.locals}
  | .freeze name =>
    let (n,.bytes xs)::tail := m.locals | none
    guard (n == name)
    silent {m with locals := tail, control := .values [.bytes xs]}

/-- Unwind one lexical scope per transition. In particular continue cannot
    leak a range index, a builder or a temporary shadow into the next pass.
    A function boundary cannot be crossed by either loop transfer. -/
private def transfer (m : Machine) (k : Kont) (result : Option (List Scalar)) : Transition :=
  match k with
  | .restore _ => none
  | .boundary mode => silent (m.resume (result.elim (.runLoop mode) Control.values))
  | .pop n => silent {m with locals := m.locals.drop n}
  | .freeze _ => silent {m with locals := m.locals.drop 1}
  | _ => silent m

def transition (d : Document) (m : Machine) : Transition :=
  match m.control with
  | .start body =>
    if precompileActive m.evm then do
      let (s,events) ← dispatchPrecompile m.evm
      return ({m with evm := s, control := .values []},events)
    else silent (m.resume (.eval body))
  | .eval e => beginExpr m e
  | .values vs => match m.stack with
    | [] => none
    | k::ks => deliver {m with stack := ks} k vs
  | .args t rev [] => applyTarget d m t rev.reverse
  | .args t rev (a::as) => silent (m.push (.collect t rev as) a)
  | .runLoop (.repeatBody body) => silent (m.push (.boundary (.repeatBody body)) body)
  | .runLoop (.range n i limit body) =>
    if i < limit then
      silent {m with
        control := .eval body, locals := (n,.uint (.ofNat i))::m.locals
        stack := .pop 1 :: .boundary (.range n (i+1) limit body) :: m.stack}
    else silent (m.resume (.values [.unit]))
  | .transfer result => match m.stack with
    | [] => none
    | k::ks => transfer {m with stack := ks} k result
  | .child name => afterNative m name (nested name m.evm)

def Document.step (d : Document) (m : Machine) : Transition :=
  if m.done then none else transition d m

theorem Document.halted {d : Document} {m : Machine} (h : m.done = true) :
    d.step m = none := by simp [step,h]

/-- A stuck program has violated a language precondition, such as the bounds
    of a strict slice. It is never translated into a synthetic EVM revert. -/
inductive Status where
  | finished | stuck | incomplete
  deriving Repr, DecidableEq

structure Report where
  status : Status
  state : Machine
  events : List Event

def runFrom (d : Document) (m : Machine) (budget : Nat) (rev : List Event := []) : Report :=
  if m.done then ⟨.finished,m,rev.reverse⟩ else
  match budget with
  | 0 => ⟨.incomplete,m,rev.reverse⟩
  | n+1 => match d.step m with
    | none => ⟨.stuck,m,rev.reverse⟩
    | some (t,events) => runFrom d t n (events.reverse ++ rev)

def Document.run (d : Document) (input : Input) (budget : Nat) : Report :=
  runFrom d (d.start input) budget

/-- Check the supplied entry budget once. Rejection is a host decision.
    No EVM transition (including an exceptional halt) is fabricated. -/
def Document.runChecked (d : Document) (input : Input) (budget : Nat) : Option Report :=
  if d.entryGas.admits input.gas then some (d.run input budget) else none

theorem Document.runChecked_eq (d : Document) (i : Input) (budget : Nat)
    (ok : d.entryGas.admits i.gas = true) :
    d.runChecked i budget = some (d.run i budget) := by
  simp [runChecked, ok]

end EvmLang.High
