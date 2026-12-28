import EvmLang.Events
import EvmLang.Primitives

/-!
Osaka primitives for the structured language. The current frame never
fetches instructions from its code. Even for a dynamic external call,
the operation and values consumed here are determined by the language
expression. The environment code image is a data value.
Only external frames execute bytecode, including reentrant invocations.

Numbers follow the reference stack operand order (top first). Logical
bytes versions take one value instead of an offset/size pair. Their
memory expansion must be accounted for in the source node's resource
attributes. An interaction can instead borrow typed views of the shared
byte builder. Their ranges are resolved at the interaction to retain the
atomic charge, fault order, aliasing and partial reply semantics.
-/
namespace EvmLang.High
open EvmSemantics EVM EvmLang.Pure

/-- The primitive table excludes PC, JUMP, JUMPI, JUMPDEST and any
    instruction dispatch. PC values may be represented as literals. -/
private def operation : String → Option Operation
  | "evm.address" => some (.Env .ADDRESS)
  | "evm.balance" => some (.Env .BALANCE)
  | "evm.origin" => some (.Env .ORIGIN)
  | "evm.caller" => some (.Env .CALLER)
  | "evm.callvalue" => some (.Env .CALLVALUE)
  | "evm.calldataload" => some (.Env .CALLDATALOAD)
  | "evm.calldatasize" => some (.Env .CALLDATASIZE)
  | "evm.codesize" => some (.Env .CODESIZE)
  | "evm.gasprice" => some (.Env .GASPRICE)
  | "evm.extcodesize" => some (.Env .EXTCODESIZE)
  | "evm.extcodehash" => some (.Env .EXTCODEHASH)
  | "evm.returndatasize" => some (.Env .RETURNDATASIZE)
  | "evm.blockhash" => some (.Block .BLOCKHASH)
  | "evm.coinbase" => some (.Block .COINBASE)
  | "evm.timestamp" => some (.Block .TIMESTAMP)
  | "evm.number" => some (.Block .NUMBER)
  | "evm.prevrandao" => some (.Block .PREVRANDAO)
  | "evm.gaslimit" => some (.Block .GASLIMIT)
  | "evm.chainid" => some (.Block .CHAINID)
  | "evm.selfbalance" => some (.Block .SELFBALANCE)
  | "evm.basefee" => some (.Block .BASEFEE)
  | "evm.blobhash" => some (.Block .BLOBHASH)
  | "evm.blobbasefee" => some (.Block .BLOBBASEFEE)
  | "evm.sload" => some (.StackMemFlow .SLOAD)
  | "evm.sstore" => some (.StackMemFlow .SSTORE)
  | "evm.tload" => some (.StackMemFlow .TLOAD)
  | "evm.tstore" => some (.StackMemFlow .TSTORE)
  | "evm.gas" => some (.StackMemFlow .GAS)
  | "evm.log0" | "evm.emit0" => some (.Log ⟨0⟩)
  | "evm.log1" | "evm.emit1" => some (.Log ⟨1⟩)
  | "evm.log2" | "evm.emit2" => some (.Log ⟨2⟩)
  | "evm.log3" | "evm.emit3" => some (.Log ⟨3⟩)
  | "evm.log4" | "evm.emit4" => some (.Log ⟨4⟩)
  | "evm.create" | "evm.create_from" => some (.System .CREATE)
  | "evm.create2" | "evm.create2_from" => some (.System .CREATE2)
  | "evm.call" | "evm.call_into" => some (.System .CALL)
  | "evm.callcode" | "evm.callcode_into" => some (.System .CALLCODE)
  | "evm.delegatecall" | "evm.delegatecall_into" => some (.System .DELEGATECALL)
  | "evm.staticcall" | "evm.staticcall_into" => some (.System .STATICCALL)
  | "evm.selfdestruct" => some (.System .SELFDESTRUCT)
  | _ => none

private def numericKinds (n : Nat) : List Kind := List.replicate n .number

private def nativeInputs (name : String) (op : Operation) : List Kind :=
  match name with
  | "evm.create_from" => [.number,.view]
  | "evm.create2_from" => [.number,.view,.number]
  | "evm.call_into" | "evm.callcode_into" => [.number,.number,.number,.view,.view]
  | "evm.staticcall_into" | "evm.delegatecall_into" => [.number,.number,.view,.view]
  | "evm.emit0" | "evm.emit1" | "evm.emit2" | "evm.emit3" | "evm.emit4" =>
    .view :: numericKinds (op.popArity - 2)
  | _ => match op with
    | .Log l => .bytes :: numericKinds l.topics.val
    | .System .CALL | .System .CALLCODE => [.number,.number,.number,.bytes]
    | .System .STATICCALL | .System .DELEGATECALL => [.number,.number,.bytes]
    | .System .CREATE => [.number,.bytes]
    | .System .CREATE2 => [.number,.bytes,.number]
    | _ => numericKinds op.popArity

private def nativeOutputs (op : Operation) : List Kind :=
  match op with
  | .System .CALL | .System .CALLCODE | .System .STATICCALL | .System .DELEGATECALL =>
    [.boolean,.bytes]
  | .System .CREATE | .System .CREATE2 => [.number,.bytes]
  | .System .SELFDESTRUCT | .System .RETURN | .System .REVERT => []
  | _ => if op.pushArity == 0 then [.unit] else [.number]

/-- An empty result list indicates no normal successor. Ordinary effects
    such as stores return Unit. Materializing a logical calldata or return
    data snapshot pays no implicit copying fee. -/
def nativeSignature (name : String) : Option (List Kind × List Kind) :=
  match name with
  | "return" | "revert" => some ([.bytes],[])
  | "stop" | "invalid" | "evm.bad_jump" | "evm.bad_branch" => some ([],[])
  | "evm.stack_underflow" => some ([.number],[])
  | "resource.paid_words" => some ([],[.number])
  | "abi.head" => some ([.number],[.number])
  | "abi.element" | "abi.field" => some ([.number,.number],[.number])
  | "evm.accountCode" => some ([.number],[.bytes])
  | "evm.calldata" | "evm.code" | "evm.returndata" => some ([],[.bytes])
  | _ => (operation name).map fun op => (nativeInputs name op, nativeOutputs op)

abbrev NativeResult := State × List Scalar × List Event

/-- A private scratch window exposes the *value* to the pinned primitive.
    The original expansion has its own execution site in the resource plan.
    Never round a length modulo 2^256. -/
private def stage (s : State) (args : List Scalar) (op : Operation) :
    Option (State × Bool) := do
  let mut inputs : Array UInt256 := #[]
  let mut window : Option ByteArray := none
  for arg in args do
    match arg with
    | .bytes bytes =>
      guard (window.isNone && decide (bytes.length < UInt256.size))
      inputs := (inputs.push 0).push (UInt256.ofNat bytes.length)
      window := some ⟨bytes.toArray⟩
    | .view start count => inputs := (inputs.push start).push count
    | v => inputs := inputs.push (← v.numeric)
  match window with
  | none => return ({s with stack := inputs.toList},false)
  | some data =>
    let trailing := match op with
      | .System .CALL | .System .CALLCODE | .System .STATICCALL | .System .DELEGATECALL =>
        [0,0] -- full immutable result, no implicit copy to caller memory
      | _ => []
    let words := MachineState.activeWordsAfter 0 0 data.size
    return ({s with stack := inputs.toList ++ trailing, memory := data,
                    activeWords := UInt256.ofNat words},true)

/-- Replace only the scratch window. On entry to a child the caller has
    already been suspended, so restore the saved frame, never the child. -/
private def unstage (original t : State) : State :=
  match t.callStack with
  | [] => {t with memory := original.memory, activeWords := original.activeWords}
  | f :: fs =>
    let caller := {f with memory := original.memory, activeWords := original.activeWords}
    {t with callStack := caller :: fs}

/-- The pinned evaluator charges a base fee first. Some handlers then
    charge a total from the original state, others add dynamic charges to
    the paid state. Passing both states preserves this distinction and all
    fault priorities, including the SSTORE sentry. -/
def applyOperation (op : Operation) (s : State) : State :=
  let base := Gas.baseCost s.fork op
  if h : base ≤ s.gasAvailable then
    let paid := s.consumeGas base h
    let result : Except ExecutionException State := match op with
      | .Env .CALLDATACOPY | .Env .CODECOPY | .Env .EXTCODECOPY | .Env .RETURNDATACOPY => .error .InvalidInstruction
      | .Env e => stepF.env s paid e
      | .Block b => stepF.block s paid b
      | .StackMemFlow .SLOAD => stepF.stackMemFlow s paid .SLOAD
      | .StackMemFlow .SSTORE => stepF.stackMemFlow s paid .SSTORE
      | .StackMemFlow .TLOAD => stepF.stackMemFlow s paid .TLOAD
      | .StackMemFlow .TSTORE => stepF.stackMemFlow s paid .TSTORE
      | .StackMemFlow .GAS => stepF.stackMemFlow s paid .GAS
      | .System .RETURN | .System .REVERT => .error .InvalidInstruction
      | .Log l => stepF.log s paid l
      | .System x => stepF.system s paid x
      | _ => .error .InvalidInstruction
    match result with
    | .ok t => t
    | .error e => {s with halt := .Exception e}
  else {s with halt := .Exception .OutOfGas}

/-- A child, even if already halted, must resume its suspended caller
    before a logical result exists. The complete return-data buffer is
    retained independently of any explicit output-memory window. -/
def collect (op : Operation) (t : State) (events : List Event) :
    Option NativeResult := do
  unless t.callStack.isEmpty && t.isRunning do return (t,[],events)
  let values ← match nativeOutputs op with
    | [.boolean,.bytes] => do
      let flag ← t.stack.head?
      pure [Scalar.boolean (flag.toNat != 0), .bytes t.returnData.data.toList]
    | [.number,.bytes] => do
      pure [.uint (← t.stack.head?), .bytes t.returnData.data.toList]
    | [.number] => do pure [.uint (← t.stack.head?)]
    | [.unit] => some [.unit]
    | _ => none
  return ({t with stack := []},values,events)

private def finish (s : State) (halt : HaltKind) (data : ByteArray) : NativeResult :=
  let t := {s with halt, hReturn := data}
  (t,[],observeExit t)

/-- A terminal fault still checks the source instruction's gas threshold.
    The reference exception records the gas at the start of the instruction,
    including when the base check succeeds but the instruction then fails. -/
private def checkedFault (s : State) (minimum : Nat) (reason : ExecutionException) : NativeResult :=
  finish s (.Exception (if minimum ≤ s.gasAvailable then reason else .OutOfGas)) s.hReturn

private def invoke (name : String) (args : List Scalar) (s : State) : Option NativeResult := do
  let op ← operation name
  guard (s.callStack.isEmpty && s.isRunning && nativeInputs name op == args.map ScalarKind)
  let (input, scratch) ← stage s args op
  let out := applyOperation op input
  let t := if scratch then unstage s out else out
  collect op t (operationEvents op input t ++ observeExit t)

/-- Execute at a running, ordinary top frame. Only the structured program
    selects the operation. A type/arity error yields none, never a forged
    EVM failure. Check callStack before taking another high-language step. -/
def native (name : String) (args : List Scalar) (s : State) : Option NativeResult :=
  match name, args with
  | "stop", [] => some (finish s .Success .empty)
  | "invalid", [] => some (finish s (.Exception .InvalidInstruction) s.hReturn)
  | "evm.bad_jump", [] => some (checkedFault s (Gas.baseCost .Osaka .JUMP) .BadJumpDestination)
  | "evm.bad_branch", [] => some (checkedFault s (Gas.baseCost .Osaka .JUMPI) .BadJumpDestination)
  | "evm.stack_underflow", [minimum] => do
    return checkedFault s (← minimum.numeric).toNat .StackUnderflow
  | "return", [.bytes data] => some (finish s .Returned ⟨data.toArray⟩)
  | "revert", [.bytes data] => some (finish s .Reverted ⟨data.toArray⟩)
  | "resource.paid_words", [] => some (s,[.uint s.activeWords],[])
  | "evm.accountCode", [owner] => do
    let addr := AccountAddress.ofUInt256 (← owner.numeric)
    let warmed := {s with substate := s.substate.addAccessedAccount addr}
    return (warmed,[.bytes (s.accountMap addr).code.data.toList],[])
  | "evm.calldata", [] => some (s,[.bytes s.executionEnv.calldata.data.toList],[])
  | "evm.code", [] => some (s,[.bytes s.executionEnv.code.data.toList],[])
  | "evm.returndata", [] => some (s,[.bytes s.returnData.data.toList],[])
  | "abi.head", [index] => do
    let i ← index.numeric
    guard (4 + 32 * i.toNat < UInt256.size)
    invoke "evm.calldataload" [.uint (.ofNat (4 + 32 * i.toNat))] s
  | "abi.element", [base,index] | "abi.field", [base,index] => do
    let start ← base.numeric
    let word ← index.numeric
    invoke "evm.calldataload" [.uint (32 * word + start)] s
  | _, _ => invoke name args s

/-- A head slot denotes a word index in the encoded parameter block.
    A static tuple can occupy several such words. Short input pads on the right. -/
theorem head_read (s : State) (i : UInt256) (fits : 4 + 32*i.toNat < UInt256.size) :
    native "abi.head" [.uint i] s =
    native "evm.calldataload" [.uint (.ofNat (4 + 32*i.toNat))] s := by
  simp [native, Scalar.numeric, guard, fits]

/-- Element and field use the original modular byte offset. Neither inserts
    a bounds check or assumes that a dynamic offset is canonical. -/
theorem element_read (s : State) (start word : UInt256) :
    native "abi.element" [.uint start,.uint word] s =
    native "evm.calldataload" [.uint (32 * word + start)] s := rfl

theorem field_read (s : State) (start word : UInt256) :
    native "abi.field" [.uint start,.uint word] s =
    native "evm.calldataload" [.uint (32 * word + start)] s := rfl

/-- An Osaka final PUSH with a short immediate right-pads missing bytes.
    This correction applies solely in the nested bytecode interpreter.
    Keep it structurally identical to the pinned reference adapter. -/
private def pushWidth (b : UInt8) : Nat :=
  if 0x60 ≤ b && b ≤ 0x7f then b.toNat - 0x5f else 0

def nestedNext (s : State) : State := Id.run do
  let next := EVM.stepF s
  let pc := s.pc.toNat
  let code := s.executionEnv.code
  let some b := code[pc]? | return next
  let missing := pushWidth b - (code.size - (pc+1))
  if missing == 0 || !s.isRunning || !next.isRunning then return next
  if precompileActive s then return next
  match next.stack with
  | word :: rest => return {next with stack := UInt256.ofNat (word.toNat <<< (8*missing)) :: rest}
  | [] => return next

/-- Drive one nested transition, never a fuel-bounded replacement for
    the whole interaction. An interrupted run can retain this exact prefix. -/
def nested (name : String) (s : State) : Option NativeResult := do
  guard (!s.callStack.isEmpty)
  let op ← operation name
  match op with
  | .System .CALL | .System .CALLCODE | .System .STATICCALL | .System .DELEGATECALL
  | .System .CREATE | .System .CREATE2 =>
    let t := nestedNext s
    collect op t (observe s t)
  | _ => none

/-- Entry precompile dispatch is independent of code, even if the supplied
    context happens to contain executable bytes. -/
def dispatchPrecompile (s : State) : Option (State × List Event) :=
  if active : precompileActive s then
    let t := match Precompile.runWithConfig s.executionEnv.precompileConfig s.fork
        s.executionEnv.codeAddr s.executionEnv.calldata s.gasAvailable active with
      | .success output used =>
        {s with halt := .Returned, hReturn := output, gasAvailable := s.gasAvailable-used}
      | .outOfGas =>
        {s with halt := .Exception .OutOfGas, hReturn := .empty, gasAvailable := 0}
    some (t,observeExit t)
  else none

theorem native_stop (s : State) :
    native "stop" [] s = some ({s with halt := .Success, hReturn := .empty},[],
      observeExit {s with halt := .Success, hReturn := .empty}) := rfl

theorem dispatchPrecompile_eq (s : State) (running : s.isRunning = true)
    (h : precompileActive s = true) :
    dispatchPrecompile s = some (EVM.stepF s, observe s (EVM.stepF s)) := by
  have status : s.halt = .Running := by
    cases hs : s.halt <;> simp_all [State.isRunning]
  have raw : EVM.stepFE s =
      (match Precompile.runWithConfig s.executionEnv.precompileConfig s.fork
          s.executionEnv.codeAddr s.executionEnv.calldata s.gasAvailable h with
       | .success out used => .ok {s with halt := .Returned, hReturn := out,
                                          gasAvailable := s.gasAvailable - used}
       | .outOfGas => .ok {s with halt := .Exception .OutOfGas, hReturn := .empty,
                                  gasAvailable := 0}) := by
    simp only [stepFE, Id.run, status]
    split
    · rfl
    · rename_i inactive
      change precompileActive s = false at inactive
      simp [h] at inactive
  rw [dispatchPrecompile, dite_eq_left h]
  simp only [observe, running, h, ite_true, List.nil_append, stepF, raw]
  cases Precompile.runWithConfig s.executionEnv.precompileConfig s.fork
      s.executionEnv.codeAddr s.executionEnv.calldata s.gasAvailable h <;> rfl

theorem native_sload (s : State) (k : UInt256) (h : s.isRunning = true)
    (ht : s.callStack = []) :
    native "evm.sload" [.uint k] s =
      let input := {s with stack := [k]}
      let t := applyOperation (.StackMemFlow .SLOAD) input
      collect (.StackMemFlow .SLOAD) t
        (operationEvents (.StackMemFlow .SLOAD) input t ++ observeExit t) := by
  have live : s.halt = .Running := by
    cases he : s.halt <;> simp_all [State.isRunning]
  cases s
  simp only at live ht
  subst_vars
  rfl

end EvmLang.High
