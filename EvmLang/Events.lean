import EvmSemantics.EVM.StepF

/-!
Observations for Osaka message calls. An event is a mathematical value for
comparison in a theorem. It can carry account functions or an extensional
byte window. No event is an expression-language value available to the
executing program. In particular, a caller cannot branch on an unreported
reason for a failed CALL.
-/
namespace EvmLang.High
open EvmSemantics EVM

/-- Do not allocate a potentially enormous input when even the attempt to
    expand memory failed. The value outside the requested window is fixed,
    so unrelated bytes and the source buffer's address cannot distinguish
    two input values. -/
structure Payload where
  length : Nat
  byte : Nat → UInt8

def payloadAt (s : State) (operand : Nat) : Option Payload := do
  let offset ← s.stack[operand]?
  let size ← s.stack[operand+1]?
  return ⟨size.toNat, fun i => if i < size.toNat then
    s.memory[offset.toNat+i]?.getD 0 else 0⟩

/-- Snapshot of exactly the shared world, including logs, access lists,
    refund counter, transient slots and original persistent storage. -/
structure World where
  accounts : AccountMap
  substate : Substate

def snapshot (s : State) : World := ⟨s.accountMap, s.substate⟩

/-- The reference frame returns a raw machine state even on failure.
    Distinguish that history from the effects committed by this message.
    No transaction-level finalization is implied. -/
def effectiveWorld (start : World) (halt : HaltKind) (raw : World) : World :=
  match halt with
  | .Success | .Returned => raw
  | _ => start

inductive Attempt where
  | entered
  | fault (reason : ExecutionException)
  | depthLimit
  | balance
  | nonceLimit
  | collision
  | declined
  deriving BEq, Repr

/-- Undefined operands stay absent. In particular a failed SLOAD has no
    fabricated result, and an idempotent write retains both values. -/
structure Access where
  owner : AccountAddress
  transient : Bool
  write : Bool
  key : Option UInt256
  oldValue : Option UInt256
  value : Option UInt256
  outcome : HaltKind

structure Request where
  kind : Operation.SystemOps
  caller : AccountAddress
  gasArgument : Option UInt256
  target : Option UInt256
  value : Option UInt256
  input : Option Payload
  salt : Option UInt256
  outcome : Attempt

/-- Frame stack order determines parentage. A rejected attempt has no
    entry or resume. A child revert retains its history in these events,
    whereas the resume records the restored parent world. -/
inductive Event where
  | storage (access : Access)
  | gasRead (value : UInt256)
  | log (entry : LogEntry)
  | destroy (owner : AccountAddress) (beneficiary : Option UInt256)
      (balance : UInt256) (outcome : HaltKind) (world : World)
  | attempt (request : Request) (world : World)
  | enter (env : ExecutionEnv) (gas : Nat) (world : World)
  | resume (halt : HaltKind) (output : ByteArray) (rawGas refunded : Nat)
      (result : Option UInt256) (data : ByteArray) (child parent : World)
  | exit (halt : HaltKind) (gas : Nat) (data : ByteArray) (world : World)

/-- Top-level frame outcome. Child returns instead report the actual
    refund to the parent (which can differ from the pre-deposit gas). -/
def observeExit (s : State) : List Event :=
  if s.isDone then [.exit s.halt s.gasAvailable s.hReturn (snapshot s)] else []

private def storageAccess (s t : State) (transient write : Bool) : Access :=
  let owner := s.executionEnv.address
  let key := s.stack.head?
  let acc := s.accountMap owner
  let old := if write && t.isRunning then
      key.map (fun k => if transient then acc.tstorage k else acc.storage k)
    else none
  let value := if write then s.stack[1]? else if t.isRunning then t.stack.head? else none
  ⟨owner,transient,write,key,old,value,t.halt⟩

private def attempt (s t : State) (create : Bool) (amount : Option UInt256) : Attempt :=
  if let .Exception reason := t.halt then .fault reason
  else if s.callStack.length < t.callStack.length then .entered
  else if s.executionEnv.depth ≥ 1024 then .depthLimit
  else
    let account := s.accountMap s.executionEnv.address
    if amount.any (fun v => decide (account.balance < v)) then .balance
    else if create then
      if Account.maxNonce ≤ account.nonce.toNat then .nonceLimit else .collision
    else .declined

private def request (s t : State) (kind : Operation.SystemOps) : Request :=
  let create := decide (kind = .CREATE ∨ kind = .CREATE2)
  let valueArg := decide (kind = .CALL ∨ kind = .CALLCODE)
  let amount := if create then s.stack.head? else if valueArg then s.stack[2]? else none
  { kind, caller := s.executionEnv.address
    gasArgument := if create then none else s.stack.head?
    target := if create then none else s.stack[1]?
    value := amount
    input := payloadAt s (if create then 1 else if valueArg then 3 else 2)
    salt := if kind = .CREATE2 then s.stack[3]? else none
    outcome := attempt s t create amount }

/-- Both the high primitive and the reference step use this projection.
    It does not require the source PC and never decodes the high program. -/
def operationEvents (op : Operation) (s t : State) : List Event :=
  match op with
  | .StackMemFlow .SLOAD => [.storage (storageAccess s t false false)]
  | .StackMemFlow .SSTORE => [.storage (storageAccess s t false true)]
  | .StackMemFlow .TLOAD => [.storage (storageAccess s t true false)]
  | .StackMemFlow .TSTORE => [.storage (storageAccess s t true true)]
  | .StackMemFlow .GAS =>
    if t.isRunning then (t.stack.head?.map Event.gasRead).toList else []
  | .Log _ =>
    if t.isRunning then (t.substate.logSeries.back?.map Event.log).toList else []
  | .System .SELFDESTRUCT =>
    let owner := s.executionEnv.address
    [.destroy owner s.stack.head? (s.accountMap owner).balance t.halt (snapshot t)]
  | .System .RETURN | .System .REVERT | .System .INVALID => []
  | .System kind =>
    let r := request s t kind
    let enter := if r.outcome == .entered then
        [Event.enter t.executionEnv t.gasAvailable (snapshot t)] else []
    .attempt r (snapshot t) :: enter
  | _ => []

def precompileActive (s : State) : Bool :=
  Precompile.isPrecompileWithConfig s.executionEnv.precompileConfig s.fork s.executionEnv.codeAddr

/-- Observe a reference transition, including all nested calls. Opcode
    lookup is suppressed on resume and precompile paths even when the
    code bytes happen to spell a storage or interaction instruction. -/
def observe (before after : State) : List Event :=
  let events := if before.isRunning then
      if precompileActive before then []
      else match before.decodedOp with
        | some op => operationEvents op before after
        | none => []
    else match before.callStack with
      | [] => []
      | f :: _ =>
        [Event.resume before.halt before.hReturn before.gasAvailable
          (after.gasAvailable - f.gasAvailable) after.stack.head? after.returnData
          (snapshot before) (snapshot after)]
  events ++ observeExit after

end EvmLang.High
