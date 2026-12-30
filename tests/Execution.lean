import EvmLang.Check

/-!
End-to-end language tests. Each execution goes through the checked printer
and the parser first. Only the parsed document and ordinary message inputs
are passed to the interpreter. No decompiler, HIR or certificate is loaded.
-/

open EvmLang EvmLang.High EvmSemantics EVM

private def env : Input :=
  { environment := { (default : ExecutionEnv) with
      address := 90, codeAddr := 90, permitStateMutation := true,
      calldata := ⟨#[0xab,0xcd]⟩ }
    accounts := .empty, substate := .empty, gas := 100000 }

private def execute (d : Document) (gas : Nat := 100000) (budget : Nat := 1000) :
    Option Report := do
  let text ← d.exportText
  let parsed ← High.parseWhole text
  return parsed.run {env with gas} budget

private def test (b : Option Bool) := b.getD false

private def num (n : UInt256) : Expr := .literal (.uint n)
private def bytes (xs : Octets) : Expr := .literal (.bytes xs)
private def op (name : String) (args : List Expr) : Expr := .apply name [] args
private def ret (e : Expr) := op "return" [e]
private def byteOf (e : Expr) := Expr.apply "pack_bytes" [.uint 8] [e]
private def mainDoc (e : Expr) : Document := {functions := [], body := e}

-- 60205f205f5260205ff3 computes the digest of 32 zero bytes. A leading
-- PUSH0 POP changes neither that value nor the display, but raises the
-- success threshold by 4. Memory expansion belongs to the first hash,
-- not a second time to the write or the final return.
private def hashDoc (extra : Bool) : Document :=
  let earlier : List Fee := if extra then [.fixed 2,.fixed 2] else []
  let costs : List Fee := [.fixed 3,.fixed 2,.memory 30 (.const 0) (.const 32) 6,
    .fixed 2,.memory 3 (.const 0) (.const 32) 0,.fixed 3,.fixed 2,
    .memory 0 (.const 0) (.const 32) 0]
  mainDoc (.meter (earlier ++ costs) (ret (op "evm.keccak256" [op "bytes.zeros" [num 32]])))

#guard (hashDoc false).reading == "return evm.keccak256(bytes.zeros(32))"
#guard (hashDoc false).reading == (hashDoc true).reading
#guard (hashDoc false).pretty != (hashDoc true).pretty
#guard (parseRaw (hashDoc false).reading).isNone

private def succeeds (d : Document) (gas leftover : Nat) := test do
  let r ← execute d gas
  let [.exit .Returned balance data _] := r.events | none
  let digestValue : UInt256 :=
    0x290decd9548b62a8d60345a988386fc84ba6bc95484008f6362f93160ef3e563
  return decide (r.status = .finished) && balance == leftover &&
    data.data.toList == be32 digestValue && r.state.evm.activeWords == 1

private def oog (d : Document) (gas : Nat) := test do
  let r ← execute d gas
  let [.exit (.Exception .OutOfGas) _ data _] := r.events | none
  return decide (r.status = .finished) && data.size == 0

#guard oog (hashDoc false) 53
#guard succeeds (hashDoc false) 54 0
#guard succeeds (hashDoc false) 58 4
#guard oog (hashDoc true) 54
#guard oog (hashDoc true) 57
#guard succeeds (hashDoc true) 58 0

-- Dynamic cost uses a resolved variable. Identical total cost with another
-- checkpoint order would not give the same observable GAS result.
private def inspectGas := mainDoc (.bind false [some 0] (num 3)
  (.meter [.amount (.var 0)] (.bind false [some 1] (op "evm.gas" [])
    (.meter [.fixed 5] (ret (byteOf (.var 1)))))))

#guard test do
  let r ← execute inspectGas 11
  let [.gasRead n, .exit .Returned 1 data _] := r.events | none
  return n == 6 && data.data == #[6]

#guard test do
  let r ← execute inspectGas 9
  let [.gasRead n, .exit (.Exception .OutOfGas) 4 _ _] := r.events | none
  return n == 4

-- Two reads, one slot, two observations. The second is warm. Ordered
-- argument evaluation also matters when both operands are effectful.
private def twice := mainDoc (ret (byteOf (op "+"
  [op "evm.sload" [num 7], op "evm.sload" [num 7]])))

#guard test do
  let r ← execute twice 2200
  let [.storage a,.storage b,.exit .Returned 0 data _] := r.events | none
  return a.key == some 7 && b.key == a.key && a.value == some 0 && b.value == a.value &&
    data.data == #[0]

#guard test do
  let r ← execute twice 2199
  let [.storage a,.storage b,.exit (.Exception .OutOfGas) _ _ _] := r.events | none
  return a.value == some 0 && a.outcome == .Running && b.value.isNone &&
    b.outcome == .Exception .OutOfGas

#guard test do
  let readSlots := mainDoc (ret (byteOf (op "-"
    [op "evm.sload" [num 9], op "evm.sload" [num 8]])))
  let r ← execute readSlots
  let [.storage a,.storage b,.exit .Returned _ _ _] := r.events | none
  return a.key == some 9 && b.key == some 8

-- A skipped operand must not charge its fee or access storage.
#guard test do
  let cond := Expr.andThen (.literal (.boolean false))
    (.meter [.fixed 100] (op "==" [op "evm.sload" [num 0],num 0]))
  let r ← execute (mainDoc (.branch cond (op "invalid" []) (op "stop" []))) 0
  let [.exit .Success 0 _ _] := r.events | none
  return true

-- Two nested identity calls. The first data snapshot survives the second
-- call even though RETURNDATA now points to the second reply.
private def calls : Document :=
  let invoke := fun data => op "evm.call" [num 5000,num 4,num 0,bytes data]
  mainDoc (.bind false [some 1,some 2] (invoke [0xaa,0xbb])
    (.bind false [some 3,none] (invoke [0xcc])
      (.branch (.andThen (.var 1) (.var 3))
        (ret (op "++" [.var 2,op "evm.returndata" []])) (op "invalid" []))))

#guard test do
  let r ← execute calls
  let [.attempt a _,.enter _ 5000 _,.resume ..,
       .attempt b _,.enter _ 5000 _,.resume ..,.exit .Returned _ data _] := r.events | none
  return a.target == some 4 && b.target == some 4 && data.data == #[0xaa,0xbb,0xcc]

-- A child fault is returned as a failed call. It is not automatically
-- propagated to the caller. The caller chooses its own response.
#guard test do
  let call := op "evm.staticcall" [num 1,num 4,bytes [0x33]]
  let d := mainDoc (.bind false [some 0,none] call
    (.branch (.var 0) (op "invalid" []) (ret (bytes [9]))))
  let r ← execute d
  let [.attempt _ _,.enter _ 1 _,.resume (.Exception .OutOfGas) ..,
       .exit .Returned _ data _] := r.events | none
  return data.data == #[9]

-- The helper's parameter shadows x0 but cannot overwrite its caller.
-- Only the selected iterations of the loop reach its annotated call site.
private def buildDoc : Document :=
  let f : Func := ⟨1, [(0,.number)], [.bytes], byteOf (op "+" [.var 0, num 1])⟩
  let skip := op "==" [.var 1,num 1]
  let updated := op "append" [.var 2,.meter [.fixed 3] (.invoke 1 [.var 1])]
  let loopBody := Expr.branch skip .nextIter (.assign 2 updated)
  let builder := Expr.builder 2 (bytes []) (.forIn 1 (num 4) loopBody)
  {functions := [f], body := .bind false [some 0] (num 7)
    (ret (op "++" [builder,byteOf (.var 0)]))}

#guard test do
  let r ← execute buildDoc 9
  let [.exit .Returned 0 data _] := r.events | none
  return data.data == #[1,3,4,7]

#guard oog buildDoc 8

-- Continue unwinds an inner lexical scope. Break returns a pair. The
-- while expression produces Unit, and only explicit mut bindings change.
private def loopDoc : Document :=
  let increment := Expr.assign 0 (op "+" [.var 0,num 1])
  let pre := Expr.whileDo (op "<" [.var 0,num 2]) increment
  let iterate := Expr.seq increment (.branch (op "<" [.var 0,num 4])
    (.bind false [some 0] (num 99) .nextIter)
    (.exitLoop (.tuple [.var 0,op "+" [.var 0,num 3]])))
  let repeatExpr := Expr.loop [.number,.number] iterate
  mainDoc (.bind true [some 0] (num 0) (.seq pre
    (.bind false [some 1,some 2] repeatExpr
      (ret (.apply "pack_bytes" [.uint 8,.uint 8] [.var 1,.var 2])))))

#guard test do
  let r ← execute loopDoc 0
  let [.exit .Returned 0 data _] := r.events | none
  return data.data == #[4,7]

-- Budget exhaustion, a violated slice precondition, and genuine OOG
-- are separate outcomes. The test driver may resume an incomplete run.
#guard test do
  let d := mainDoc (.loop [] .nextIter)
  let r ← execute d 0 40
  return decide (r.status = .incomplete) && r.events.isEmpty && r.state.evm.isRunning

#guard test do
  let d := mainDoc (ret (op "slice" [bytes [],num 1,num 0]))
  let r ← execute d 50
  return decide (r.status = .stuck) && r.events.isEmpty && r.state.evm.gasAvailable == 50

#guard test do
  let d := hashDoc false
  let r ← execute d 54 5
  let resumed := runFrom d r.state 200 r.events.reverse
  return decide (r.status = .incomplete ∧ resumed.status = .finished) &&
    resumed.state.evm.halt == .Returned && resumed.state.evm.gasAvailable == 0

-- Bad documents reach the syntax parser, then fail the type/effect checker.
-- Even unused declaration bodies and untaken branches have to pass.
private def rejected (d : Document) : Bool :=
  d.printChecked.isSome && !d.valid && d.exportText.isNone && (High.parseWhole d.pretty).isNone

private def badMain (e : Expr) : Bool := rejected (mainDoc e)

private def badFunction (body : Expr) : Bool :=
  let leaf : Func := ⟨0,[],[.number], body⟩
  let parent : Func := ⟨1,[],[.number], .invoke 0 []⟩
  rejected {functions := [leaf,parent], body := ret (byteOf (.invoke 1 []))}

#guard badFunction (op "evm.sload" [num 0])
#guard badFunction (op "evm.calldataload" [num 0])
#guard badFunction (op "evm.gas" [])
#guard badFunction (op "evm.timestamp" [])
#guard badFunction (.seq (op "evm.tstore" [num 0,num 1]) (num 7))
#guard badFunction (.seq (op "evm.log0" [bytes []]) (num 7))
#guard badFunction (.seq (op "evm.call" [num 1000,num 4,num 0,bytes []]) (num 7))
#guard badFunction (.seq (op "evm.create" [num 0,bytes []]) (num 7))
#guard badFunction (.branch (.literal (.boolean true)) (num 7) (op "invalid" []))
#guard badFunction (.branch (.literal (.boolean true)) (num 7) (ret (bytes [1])))
#guard badFunction (.branch (.literal (.boolean true)) (num 7) (op "revert" [bytes []]))
#guard badFunction (.branch (.literal (.boolean true)) (num 7) (.var 5))
#guard badFunction (.invoke 1 [])
#guard badFunction (.invoke 0 [])
#guard badFunction (.meter [.amount (.var 5)] (num 6))

-- Capturing a caller binding, writing a parameter or shadowing a function
-- declaration would violate the checked closed-function contract.
#guard rejected {
  functions := [⟨0,[],[.number],.var 0⟩],
  body := .bind false [some 0] (num 1) (ret (byteOf (.invoke 0 [])))}
#guard rejected {
  functions := [⟨0,[(0,.number)],[.number],.seq (.assign 0 (num 1)) (.var 0)⟩],
  body := op "stop" []}
#guard rejected {
  functions := [⟨0,[],[.number],num 0⟩,⟨0,[],[.number],num 1⟩],
  body := op "stop" []}
#guard rejected {
  functions := [⟨0,[(0,.number),(0,.number)],[.number],.var 0⟩],
  body := op "stop" []}

-- Scope, arity, immutable bindings, mutable types, condition types and
-- transfers to the nearest enclosing loop are checked structurally.
#guard badMain (num 0)
#guard badMain (.nextIter)
#guard badMain (.exitLoop (num 4))
#guard badMain (.branch (num 1) (op "stop" []) (op "invalid" []))
#guard badMain (.bind false [some 0] (num 9) (.seq (.assign 0 (num 2)) (op "stop" [])))
#guard badMain (.bind true [some 0] (num 9) (.seq (.assign 0 (bytes [])) (op "stop" [])))
#guard badMain (.seq (.bind false [some 0] (bytes []) .nextIter) (ret (.var 0)))
#guard badMain (.seq (.bind false [some 0] (bytes []) (.var 0)) (ret (.var 0)))
#guard badMain (.seq (.forIn 0 (num 2) (.literal .unit)) (ret (byteOf (.var 0))))
#guard badMain (.seq (.forIn 0 (num 2) (.assign 0 (num 3))) (op "stop" []))
#guard badMain (.seq (.loop [.number] (.exitLoop (bytes []))) (op "stop" []))
#guard badMain (.seq (.whileDo (.literal (.boolean true)) (.exitLoop (num 7))) (op "stop" []))
#guard badMain (.loop [] (.exitLoop (.literal .unit)))
#guard badMain (.bind false [some 0,some 0] (.tuple [num 1,num 2]) (op "stop" []))
#guard badMain (.bind false [some 0] (.tuple [num 1,num 2]) (op "stop" []))
#guard badMain (.meter [.branch 0 1 2] (op "stop" []))
#guard badMain (.bind false [some 0] (bytes []) (.meter [.amount (.var 0)] (op "stop" [])))
#guard badMain (.bind false [some 0] (num 1) (.meter [.branch 0 1 2] (op "stop" [])))
#guard badMain (.apply "unpack_bytes" [] [bytes []])
#guard badMain (.apply "abi.decode" [] [bytes []])
#guard (parseRaw (header ++ "\nevm.jump(7)")).isNone
#guard (parseRaw (header ++ "\ntoken.transfer(1, 2)")).isNone
#guard badMain (ret (op "+" [.literal (.length 2),num 1]))

-- Positive control. A pure function can compute with explicit inputs and
-- call an earlier pure declaration, with fees particular to each call site.
#guard test do
  let double : Func := ⟨0, [(0,.number)], [.number], op "+" [.var 0, .var 0]⟩
  let quadruple : Func := ⟨1, [(1,.number)], [.number], .invoke 0 [.invoke 0 [.var 1]]⟩
  let a := Expr.meter [.fixed 2] (.invoke 1 [num 3])
  let b := Expr.meter [.fixed 5] (.invoke 1 [num 3])
  let d : Document := {
    functions := [double,quadruple],
    body := ret (.apply "pack_bytes" [.uint 8,.uint 8] [a,b])}
  let r ← execute d 7
  let [.exit .Returned 0 data _] := r.events | none
  return data.data == #[12,12] && oog d 6

-- Legal static layout names must survive the actual parser. The selector
-- and the ABI argument sequence are ordinary byte values.
#guard test do
  let fields : List Field := [.uint 112,.uint 112,.uint 32]
  let updated := Expr.apply "with_field.at1" fields [num 1,num 0x42]
  let value := Expr.apply "field.at1" fields [updated]
  let callData := op "++" [bytes [0xa9,5,0x9c,0xbb],
    .apply "abi.encode" [.address,.uint 256] [num 9,value]]
  let r ← execute (mainDoc (ret callData)) 0
  let [.exit .Returned 0 data _] := r.events | none
  return data.data.toList == [0xa9,5,0x9c,0xbb] ++ be32 9 ++ be32 0x42

-- Binding one name saves a CallResult. Passing it to a pure function and
-- unpacking it later observe the first call, even after a second interaction.
private def savedReply : Document :=
  let extract : Func := ⟨0,[(0,.reply)],[.bytes],
    .branch (op "reply.success" [.var 0]) (op "reply.data" [.var 0]) (bytes [])⟩
  let first := op "evm.call" [num 5000,num 4,num 0,bytes [0xaa]]
  let second := op "evm.staticcall" [num 5000,num 4,bytes [0xbb]]
  let finalData := op "++" [.invoke 0 [.var 0],op "++" [.var 2,op "evm.returndata" []]]
  let unpack := Expr.bind false [some 1,some 2] (op "reply.unpack" [.var 0])
    (.branch (.var 1) (ret finalData) (op "invalid" []))
  {functions := [extract], body := .bind false [some 0] first (.seq second unpack)}

#guard test do
  let r ← execute savedReply
  let [.attempt ..,.enter ..,.resume ..,.attempt ..,.enter ..,.resume ..,
       .exit .Returned _ data _] := r.events | none
  return data.data == #[0xaa,0xaa,0xbb]

-- A real child reverts with one byte. Its caller observes false and the
-- complete failure bytes, then elects to return those bytes successfully.
#guard test do
  let child := {Account.empty with code := ⟨#[0x60,0xaa,0x5f,0x53,0x60,1,0x5f,0xfd]⟩}
  let inp := {env with accounts := env.accounts.set 80 child}
  let call := op "evm.call" [num 5000,num 80,num 0,bytes []]
  let d := mainDoc (.bind false [some 0] call
    (.branch (op "reply.success" [.var 0]) (op "invalid" []) (ret (op "reply.data" [.var 0]))))
  let parsed ← High.parseWhole (← d.exportText)
  let r := parsed.run inp 500
  let [.attempt ..,.enter ..,.resume .Reverted reply _ _ _ _ _ _, .exit .Returned _ data _] :=
    r.events | none
  return reply.data == #[0xaa] && data == reply

-- A literal cannot invent a call or its observation. Data projections
-- accept the named type, never a naked success bit or a byte buffer.
#guard test do
  let literal := Expr.literal (.reply false [0xab,0xcd])
  let r ← execute (mainDoc (ret (op "reply.data" [literal]))) 0
  let [.exit .Returned 0 data _] := r.events | none
  return data.data == #[0xab,0xcd]

#guard badMain (ret (op "reply.data" [bytes [0xaa]]))
#guard badMain (ret (op "reply.data" [.literal (.boolean true)]))
#guard badMain (ret (.literal (.reply true [1])))
#guard (High.parseWhole (High.header ++ "\nreturn reply.data(reply_literal(1, hex\"\"))")).isNone

-- No raw memory name has a signature, a parseable application or a
-- native transition, including in code that the control flow skips.
private def forbidden := ["mload", "mstore", "mstore8", "mcopy", "msize", "calldatacopy",
  "codecopy", "extcodecopy", "returndatacopy", "keccak256.memory", "return.memory", "revert.memory",
  "call.memory", "callcode.memory", "staticcall.memory", "delegatecall.memory", "create.memory",
  "create2.memory", "log0.memory", "log1.memory", "log2.memory", "log3.memory", "log4.memory"]

#guard forbidden.all fun opcode =>
  let name := "evm." ++ opcode
  let body := mainDoc (.branch (.literal (.boolean true)) (op "stop" []) (op name [num 0]))
  (nativeSignature name).isNone && (pureTypes name []).isNone && !body.valid &&
    (parseRaw body.pretty).isNone && body.exportText.isNone

example (s : State) (args : List Scalar) :
    native "evm.mload" args s = none ∧ native "evm.mstore" args s = none ∧
    native "evm.mstore8" args s = none ∧ native "evm.mcopy" args s = none := by
  cases args <;> exact ⟨rfl,rfl,rfl,rfl⟩

#guard badFunction (.seq (.setBuffer (bytes [])) (num 0))
#guard badFunction (op "len" [.buffer])
#guard badMain (.seq (.setBuffer (num 1)) (op "stop" []))
#guard badMain (.seq (op "evm.call_into" [num 4,num 5,num 6,num 0,num 1,num 0,num 1]) (op "stop" []))

-- Whole-value assignment and snapshot overlap. The two output halves refer
-- to the value before and after the edit. Growth explicitly fills a gap.
#guard test do
  let old := Expr.var 0
  let next := op "overlay" [.buffer, num 1, op "slice_zero_padded" [.buffer,num 0,num 3]]
  let body := Expr.seq (.setBuffer (bytes [1,2,3,4]))
    (.bind false [some 0] .buffer
      (.seq (.setBuffer next) (ret (op "++" [old,op "overlay" [.buffer,num 6,bytes [5]]]))))
  let r ← execute (mainDoc body)
  return r.status == .finished && r.state.evm.hReturn.data == #[1,2,3,4,1,1,2,3,0,0,5]

#guard test do
  let expr := Expr.meter [.returnRange 3 (.const 0) (.const 1) (.const 0) 3] (op "stop" [])
  let low ← execute (mainDoc expr) 2
  let enough ← execute (mainDoc expr) 3
  return low.state.evm.halt == .Exception .OutOfGas &&
    enough.state.evm.halt == .Exception .InvalidMemoryAccess && enough.state.evm.gasAvailable == 3

#guard test do
  let body := Expr.seq (.setBuffer (bytes [0x01,0x02,0x03]))
    (.bind false [some 0, some 1]
      (op "evm.call_into" [num 5000,num 4,num 0,op "buffer.view" [num 0,num 2],op "buffer.view" [num 1,num 1]])
      (ret (op "++" [.buffer,.var 1])))
  let r ← execute (mainDoc body)
  return r.status == .finished && r.state.evm.hReturn.data == #[1,1,3,1,2]

-- Paying for a high-water mark does not manufacture data in the builder.
#guard test do
  let r ← execute (mainDoc (.meter [.memory 3 (.const 64) (.const 32) 0]
    (ret (op "++" [.buffer,byteOf (op "resource.paid_words" [])])))) 12
  return r.state.evm.hReturn.data == #[3] && r.state.evm.gasAvailable == 0
