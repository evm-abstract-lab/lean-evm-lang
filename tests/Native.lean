import EvmLang.Native

open EvmLang EvmLang.High EvmSemantics EVM

private def initial : State :=
  { (default : State) with
    accountMap := .empty
    substate := .empty
    gasAvailable := 100000
    executionEnv := { (default : ExecutionEnv) with
      fork := .Osaka, codeAddr := 90,
      address := 90, permitStateMutation := true, calldata := ⟨#[0xab,0xcd]⟩,
      -- This is data only. Dispatching on the source PC would immediately fail.
      code := ⟨#[0xfe]⟩ }
    halt := .Running }

private def check (b : Option Bool) := b.getD false

#guard (nativeSignature "evm.jump").isNone && (nativeSignature "evm.pc").isNone
#guard (native "evm.sstore" [.uint 7] initial).isNone
#guard (native "evm.sload" [.bytes [2]] initial).isNone
#guard check do
  let (t,[.uint g],[.gasRead event]) ← native "evm.gas" [] initial | none
  return g.toNat == 99998 && event == g && t.gasAvailable == 99998
#guard check do
  let (t,[.uint value],[]) ← native "evm.calldataload" [.uint 1] initial | none
  let (_, [.uint zero],[]) ← native "evm.calldataload" [.uint (.ofNat (2^256-1))] t | none
  return value.toNat == 0xcd * 2^248 && zero.toNat == 0

-- The first SLOAD is cold. A repeated read is warm, but still contributes
-- a second formal event. Even a failed third attempt must remain observable.
#guard check do
  let (t,[.uint a],[.storage first]) ← native "evm.sload" [.uint 3] initial | none
  let (u,[.uint b],[.storage again]) ← native "evm.sload" [.uint 3] t | none
  let (v,[],[.storage failed,.exit ..]) ←
    native "evm.sload" [.uint 3] {u with gasAvailable := 99} | none
  return t.gasAvailable == 97900 && u.gasAvailable == 97800 &&
    first.key == some 3 && again.key == first.key && first.value == some a &&
    again.value == some b && failed.value.isNone && failed.key == some 3 &&
    failed.outcome == .Exception .OutOfGas && v.gasAvailable == 99

#guard check do
  let (t,_,[.storage first]) ← native "evm.sstore" [.uint 7,.uint 11] initial | none
  let (_,_,[.storage again]) ← native "evm.sstore" [.uint 7,.uint 11] t | none
  let (u,_,[.storage written]) ← native "evm.tstore" [.uint 7,.uint 22] t | none
  let (_, [.uint same], [.storage read]) ← native "evm.tload" [.uint 7] u | none
  return first.oldValue == some 0 && again.oldValue == some 11 &&
    again.value == some 11 && written.transient && read.transient && same.toNat == 22 &&
    (u.accountMap 90).storage 7 == 11 && (u.accountMap 90).tstorage 7 == 22

#guard check do
  let s := {initial with executionEnv := {initial.executionEnv with permitStateMutation := false}}
  let (_,[],[.storage a,.exit ..]) ← native "evm.sstore" [.uint 1,.uint 0] s | none
  return a.outcome == .Exception .StaticModeViolation && a.write && a.value == some 0

-- The logical log's scratch buffer must not modify actual memory.
#guard check do
  let t := {initial with memory := ⟨#[0xaa]⟩,activeWords := 1}
  let (u,_,[.log entry]) ← native "evm.log1" [.bytes [1,2],.uint 42] t | none
  return t.memory == u.memory && t.activeWords == u.activeWords &&
    entry.data.data == #[1,2] && entry.topics == #[42]

#guard check do
  let (t,[.boolean ok,.bytes data],[.attempt req _]) ←
    native "evm.call" [.uint 5000,.uint 80,.uint 1,.bytes [9]] initial | none
  return !ok && data.isEmpty && req.outcome == .balance && t.callStack.isEmpty

-- Identity precompile. A two-byte reply survives a one-byte physical
-- output window. A logical call instead leaves that same memory untouched.
#guard check do
  let s := {initial with memory := ⟨#[0xaa,0xbb]⟩, activeWords := 1}
  let (t,[],[.attempt req _,.enter _ gas _]) ←
    native "evm.call_into" [.uint 5000,.uint 4,.uint 0,.view 0 2,.view 1 1] s | none
  let (u,[],[]) ← nested "evm.call_into" t | none
  let (v,[.boolean ok,.bytes data],[.resume ..]) ← nested "evm.call_into" u | none
  let (x,_,_) ← native "evm.call" [.uint 5000,.uint 4,.uint 0,.bytes [0xcc,0xdd]] v
  let (y,_,_) ← nested "evm.call" x
  let (z,[.boolean ok',.bytes data'],[.resume ..]) ← nested "evm.call" y | none
  return gas == 5000 && req.outcome == .entered && ok && ok' &&
    data == [0xaa,0xbb] && data' == [0xcc,0xdd] && v.memory.data == #[0xaa,0xaa] && z.memory == v.memory &&
    z.activeWords == s.activeWords && z.returnData.data == #[0xcc,0xdd]

-- Child: PUSH1 7 PUSH0 SSTORE PUSH0 PUSH0 REVERT. The storage event remains
-- in history, but its write and the child's access-list update roll back.
#guard check do
  let child := {Account.empty with code := ⟨#[0x60,7,0x5f,0x55,0x5f,0x5f,0xfd]⟩}
  let s := {initial with accountMap := initial.accountMap.set 80 child}
  let (a,_,_) ← native "evm.call" [.uint 50000,.uint 80,.uint 0,.bytes []] s
  let (b,_,_) ← nested "evm.call" a
  let (c,_,_) ← nested "evm.call" b
  let (d,_,[.storage write]) ← nested "evm.call" c | none
  let (e,_,_) ← nested "evm.call" d
  let (f,_,_) ← nested "evm.call" e
  let (g,_,_) ← nested "evm.call" f
  let (h,[.boolean ok,.bytes data],[.resume .Reverted _ gas refund _ _ raw committed]) ←
    nested "evm.call" g | none
  return !ok && data.isEmpty && write.owner == 80 && write.value == some 7 &&
    (raw.accounts 80).storage 0 == 7 && (committed.accounts 80).storage 0 == 0 &&
    !h.substate.isWarmStorageKey (80,0) && gas == refund && gas < 50000

-- An underflowing raw storage attempt carries the missing key as none.
#guard check do
  let s := {initial with executionEnv := {initial.executionEnv with code := ⟨#[0x54]⟩}}
  let [.storage failed,.exit ..] := observe s (stepF s) | none
  return failed.key.isNone && failed.value.isNone && failed.outcome == .Exception .StackUnderflow

-- A nested truncated PUSH2 is right-padded, identical to Osaka.next.
#guard check do
  let s := {initial with executionEnv := {initial.executionEnv with code := ⟨#[0x61,0x42]⟩}}
  return (nestedNext s).stack.head? == some 0x4200

-- Exercise the native argument adapter and event boundary as consumed by
-- a parsed document, including exceptional exits before an effect succeeds.
#guard check do
  let (t,[],[.attempt ..,.enter ..]) ← native "evm.create_from" [.uint 0,.view 0 0] initial | none
  let (u,[],[]) ← nested "evm.create_from" t | none
  let (v,[.uint a,.bytes data],[.resume ..]) ← nested "evm.create_from" u | none
  return a != 0 && data.isEmpty && v.callStack.isEmpty
#guard check do
  let (s,[],[.attempt ..,.exit ..]) ← native "evm.create2_from" [.uint 0,.view 0 1,.uint 4]
    {initial with gasAvailable := 0} | none
  return s.halt == .Exception .OutOfGas
#guard (native "evm.create_from" [.uint 0,.bytes []] initial).isNone
#guard (native "evm.create2_from" [.uint 0,.view 0 0] initial).isNone

private def fault (name : String) (args : List Scalar) (minimum : Nat) (reason : ExecutionException) :=
  check do
    let (t,[],[.exit ..]) ← native name args {initial with gasAvailable := minimum-1} | none
    let (u,[],[.exit ..]) ← native name args {initial with gasAvailable := minimum} | none
    return t.halt == .Exception .OutOfGas && u.halt == .Exception reason &&
      t.gasAvailable == minimum-1 && u.gasAvailable == minimum

#guard fault "evm.bad_jump" [] 8 .BadJumpDestination
#guard fault "evm.bad_branch" [] 10 .BadJumpDestination
#guard fault "evm.stack_underflow" [.uint 3] 3 .StackUnderflow
#guard (native "evm.bad_jump" [.uint 3] initial).isNone

-- Unaligned tails, partial words and modular indexing are observable
-- properties of the executable argument views.
#guard check do
  let s := {initial with executionEnv := {initial.executionEnv with calldata := ⟨#[0,1,2,3,0xab,0xcd]⟩}}
  let (t,[.uint head],[]) ← native "abi.head" [.uint 0] s | none
  let (_, [.uint field],[]) ← native "abi.field" [.uint 4,.uint 0] s | none
  let (_, [.uint wrapped],[]) ← native "abi.element" [.uint 4,.uint (.ofNat (2^251))] s | none
  let (_, [.uint past],[]) ← native "abi.head" [.uint 1] s | none
  return t.gasAvailable == 99997 && head.toNat == 0xabcd * 2^240 && field == head && wrapped == head && past == 0
#guard (native "abi.head" [.uint (.ofNat (2^251))] initial).isNone
#guard (native "abi.element" [.uint 0] initial).isNone
#guard check do
  let (s,[],[.exit ..]) ← native "abi.head" [.uint 0] {initial with gasAvailable := 2} | none
  return s.halt == .Exception .OutOfGas
