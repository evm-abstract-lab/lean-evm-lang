import EvmLang.Check

open EvmLang EvmLang.High

private def parse (body : String) := High.parseRaw (High.header ++ "\n" ++ body)

private def fixedHash : High.Document :=
  ⟨[], .meter [.fixed 3, .fixed 2, .memory 30 (.const 0) (.const 32) 6,
     .fixed 2, .fixed 3, .fixed 3, .fixed 2, .fixed 0]
    (.apply "return" [] [.apply "evm.keccak256" []
      [.apply "bytes.zeros" [] [.literal (.uint 32)]]]), [], .evm64⟩

private def hashText := "@gas(3, 2, memory(30, 0, 32, 6), 2, 3, 3, 2, 0) return evm.keccak256(bytes.zeros(32))"

#guard parse hashText = some fixedHash
#guard fixedHash.reading = "return evm.keccak256(bytes.zeros(32))"
#guard fixedHash.printChecked = some (High.header ++ "\n" ++ hashText)
#guard High.parseRaw fixedHash.reading = none
#guard (fixedHash.located false).spans = [
  ⟨[0,0,0,0,0], 33, 35⟩, ⟨[0,0,0,0], 21, 36⟩, ⟨[0,0,0], 7, 37⟩, ⟨[0,0], 0, 37⟩, ⟨[0], 0, 37⟩]

-- A successful parser is a function of the complete supplied bytes. A
-- hidden fee can change while the reading remains exactly the same.
#guard (parse ("@gas(2, 2) " ++ hashText)).map High.Document.reading = some fixedHash.reading
#guard parse ("@gas(2, 2) " ++ hashText) != some fixedHash

private def sample : High.Document := {
  functions := [
    ⟨0, [(0, .number), (1, .bytes)], [.bytes],
      .builder 2 (.var 1) (.forIn 3 (.var 0) (.assign 2 (.apply "append" []
        [.var 2, .literal (.bytes [1,2])])) )⟩,
    ⟨1, [(1,.number)], [.number, .boolean],
      .tuple [.var 1, .apply "<=" [] [.var 1, .literal (.uint 5)]]⟩,
    ⟨2, [], [.unit], .literal .unit⟩]
  body := .bind false [none,some 0,none]
    (.apply "unpack_bits" [.uint 112,.sint 112,.uint 32] [.apply "evm.calldataload" [] [.literal (.uint 4)]])
    (.bind true [some 1] (.literal (.uint 0))
      (.seq (.whileDo (.apply "<" [] [.var 1, .var 0])
            (.seq (.assign 1 (.apply "+" [] [.var 1, .literal (.uint 1)])) .nextIter))
        (.branch (.andThen (.literal (.boolean true)) (.orElse (.literal (.boolean false))
            (.apply ">" [] [.var 1, .literal (.uint 0)])))
          (.meter [.amount (.var 1), .exponent 10 (.const 42), .branch 3 3 2]
            (.apply "return" [] [.invoke 0 [.var 0, .literal (.bytes [255])]]))
          (.loop [.bytes] (.exitLoop (.literal (.bytes [])))))))
  code := [95,80,0] }

#guard parseRaw sample.pretty = some sample
#guard sample.printChecked = some sample.pretty
#guard !(sample.reading.contains "@code")
#guard !(sample.reading.contains "@gas")
#guard sample.reading.contains "let (_, x0, _) = unpack_bits<uint112, int112, uint32>(evm.calldataload(4))"
#guard sample.reading.contains "for x3 in 0..<x0"
#guard sample.reading.contains "fn f2() {"
#guard sample.reading.contains "return f0(x0, hex\"ff\")"
#guard (parse "stop").isSome
#guard (parse "invalid").isSome
#guard (parse "loop -> never {\n  continue\n}").isSome
#guard (parse "evm.sstore(slot.mapping(2, evm.caller()), 1);\nstop").isSome
#guard (parse "if ((x0 >= 2) && (x1 != 0)) {\n  return hex\"\"\n} else {\n  revert hex\"1234\"\n}").isSome
#guard (parse "(x0 << 1, x1)").isNone
#guard (parse "((x0 << 1), (x1 >> 2), int256(-2), length(4))").isSome
#guard (parse "return {\n  let x0 = hex\"00\";\n  x0\n}").isSome
#guard (parse "@code(hex\"abcd\")\n@code(hex\"1234\")\nstop").isNone
#guard (parse "stop\n").isNone
#guard (parse "stop stop").isNone
#guard (parse "stop;").isNone
#guard (parse "stop # comment").isNone
#guard (parse "goto 0").isNone
#guard (parse "@gas(3,) stop").isNone
#guard (parse "@gas(3)  stop").isNone
#guard (parse "@gas(mystery(2)) stop").isNone
#guard (parse "@gas(memory(3, 0, 32)) stop").isNone
#guard (parse "@gas(amount(evm.sload(7))) stop").isNone
#guard (parse "return gas 0 hex\"\"").isNone
#guard (parse "return hex\"ab\" garbage").isNone
#guard (parse "return hex\"a\"").isNone
#guard (parse "return hex\"AB\"").isNone
#guard (parse "int256(-0)").isNone
#guard (parse "length(01)").isNone
#guard (parse (EvmSemantics.UInt256.size.repr)).isNone
#guard High.parseRaw ("evm-lang/unknown osaka message\nstop") = none

-- Check the numeric token in both document projections, including the
-- boundary, a selector, an address-sized mask and a full-width digest.
private def uintSamples : High.Document :=
  ⟨[], .tuple [.literal (.uint 0), .literal (.uint 65535), .literal (.uint 65536),
    .literal (.uint 0xa9059cbb), .literal (.uint 0xffffffffffffffffffffffffffffffffffffffff),
    .literal (.uint 0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470),
    .literal (.uint 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)], [], .evm64⟩

private def uintText :=
  "(0, 65535, 0x10000, 0xa9059cbb, 0xffffffffffffffffffffffffffffffffffffffff, " ++
  "0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470, " ++
  "0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)"

#guard uintSamples.reading = uintText
#guard parse uintText = some uintSamples
#guard (parse "65536").isNone
#guard (parse "0xffff").isNone
#guard (parse "0x010000").isNone
#guard (parse "0xA9059CBB").isNone
#guard (parse "0X10000").isNone
#guard (parse "0x").isNone
#guard (parse "0x1000g").isNone
#guard (parse ("0x1" ++ String.ofList (List.replicate 64 '0'))).isNone
#guard (parse ("0x" ++ String.ofList (List.replicate 4096 'f'))).isNone

-- Other numeric grammars and byte strings retain their original spelling.
#guard (parse ("let x65536 = @gas(65536, memory(3, 65536, 65536, 0)) 0x10000;\n" ++
  "(x65536, length(65536), int256(65536), hex\"010000\")")).isSome
#guard (parse "@gas(0x10000) 0").isNone

private def viewSample : High.Document := ⟨[], .literal (.view 65536 65537), [], .evm64⟩
#guard viewSample.reading.endsWith "view_literal(65536, 65537)"
#guard parseRaw viewSample.pretty = some viewSample
#guard (parseRaw (viewSample.pretty.replace "65536" "0x10000")).isNone
#guard (parseRaw (viewSample.pretty.replace "65537" EvmSemantics.UInt256.size.repr)).isNone

-- Syntactic budgets bound individual lists and expression depth. Large
-- code-as-data literals do not consume one parser recursion per token.
private def tupleOf (n : Nat) := "(" ++ String.intercalate ", " (List.replicate n "1") ++ ")"
#guard (parse (tupleOf 4096)).isSome
#guard (parse (tupleOf 4097)).isNone
#guard (parse (String.join (List.replicate 512 "@gas(1) ") ++ "stop")).isSome
#guard (parse (String.join (List.replicate 2049 "@gas(1) ") ++ "stop")).isNone
#guard (parse (String.join (List.replicate 2048 "!(") ++ "true" ++
               String.join (List.replicate 2048 ")"))).isNone
#guard (parse (String.join (List.replicate 1500 "();\n") ++ "stop")).isSome
#guard (parse (String.join (List.replicate 1500 "();\n") ++ "stop junk")).isNone
#guard ({ functions := [], body := .apply "stop" [] [],
          code := List.replicate 49152 0 } : High.Document).printChecked.isSome

-- Exercise reduction in the Lean kernel. No native fast path is trusted.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
example : parse hashText = some fixedHash := by decide +kernel


private def buffered := "mut buffer = hex\"\";\nbuffer = overlay(buffer, 1, hex\"aabb\");\nreturn buffer"
#guard (High.parseWhole (High.header ++ "\n" ++ buffered)).isSome
#guard (parse "return buffer").isNone
#guard (parse "mut buffer = hex\"01\";\nreturn buffer").isNone
#guard (parse "mut buffer = hex\"\";\nstop").isNone
#guard (parse "mut buffer = hex\"\";\nmut buffer = hex\"\";\nreturn buffer").isNone


-- A non-palindromic path exercises the public order of the provenance API.
private def fallthrough : High.Document :=
  ⟨[], .branch (.literal (.boolean true)) (.apply "evm.bad_branch" [] [])
    (.meter [.fixed 10] (.apply "stop" [] [])), [], .evm64⟩
#guard (fallthrough.located true).spans.map Span.path =
  [[0,0],[0,1],[0,2,0],[0,2],[0]]
#guard (fallthrough.located false).spans.map Span.path =
  [[0,0],[0,1],[0,2,0],[0,2],[0]]
#guard fallthrough.printChecked.isSome

private def guarded : High.Document :=
  ⟨[], (List.range 24).foldl (fun inner _ =>
    .branch (.literal (.boolean true)) inner (.apply "invalid" [] [])) (.apply "stop" [] []), [], .evm64⟩
#guard guarded.printChecked.isSome
#guard !guarded.pretty.contains (String.ofList (List.replicate 33 ' '))

-- Only the false arm may be implicit. Explicit unit on the true side
-- must keep both branch positions and its own visible source span.
private def falseArm : Document :=
  ⟨[], .branch (.literal (.boolean true)) (.literal .unit) (.apply "invalid" [] []), [], .evm64⟩
private def falseText := "if true {\n  ()\n} else {\n  invalid\n}"
#guard parse falseText = some falseArm
#guard falseArm.reading = falseText
#guard (falseArm.located false).spans.map Span.path = [[0,0],[0,1],[0,2],[0]]
#guard ((falseArm.located false).spans[1]?).map (fun span => span.past - span.first) = some 2
#guard parse "if true { invalid }" = some
  ⟨[], .branch (.literal (.boolean true)) (.apply "invalid" [] []) (.literal .unit), [], .evm64⟩
#guard parse "if !(true) { invalid }" = some
  ⟨[], .branch (.apply "!" [] [.literal (.boolean true)]) (.apply "invalid" [] []) (.literal .unit), [], .evm64⟩
#guard (parse "if true {\n  ()\n}").isSome
#guard (parse "if false {\n  stop\n} else @gas(3) if true {\n  ()\n} else {\n  invalid\n}").isSome
#guard (parse "unless true { invalid }").isNone
#guard (parse "unless true { invalid } else {\n  stop\n}").isNone

#guard (parse "return pack_bytes<uint256>(cast<address>(abi.head(0)))").isSome
#guard (parse "return pack_bytes<uint256>(abi.element(5, 2))").isSome
#guard (parse "return pack_bytes<uint256>(abi.field(4, 1))").isSome

-- Exercise both marked projections and the inverse parser. Only the literal
-- message can use ASCII. Code and all other byte operands keep their syntax.
private def errorSample (message : String) (op := "abi.error_copy_window") : Document :=
  ⟨[],.meter [.fixed 7] (.apply "revert" [] [.apply op [] [
    .literal (.bytes [65]),.literal (.uint 128),.literal (.bytes message.toUTF8.data.toList),
    .literal (.uint 64),.literal (.uint 32)]]),[65],.evm64⟩

#guard (errorSample "0x").pretty == High.header ++ "\n@code(hex\"41\")\n" ++
  "@gas(7) revert abi.error_copy_window(hex\"41\", 128, ascii\"0x\", 64, 32)"
#guard ["", "0x", "Token: EMPTY, <1> (a) {b};", "é", "退回", "\"", "\\", "@gas(1)", "\n"].all fun msg =>
  ["abi.error_copy_window","abi.error_words_window"].all fun op =>
    let d := errorSample msg op
    High.parseWhole d.pretty == some d && (d.located false).spans.map Span.path == (d.located true).spans.map Span.path
#guard (errorSample "").reading.contains "ascii\"\""
#guard (errorSample "Token: EMPTY").reading.contains "ascii\"Token: EMPTY\""
#guard ["é", "退回", "\"", "\\", "@code(x)", "@gas(1)", "\n"].all fun msg =>
  !((errorSample msg).reading.contains "ascii")
#guard (parse "return ascii\"0x\"").isNone
#guard (parse "revert abi.error_copy_window(hex\"\", 0, hex\"41\", 0, 32)").isNone

private def unrestrictedHash := {fixedHash with entryGas := .unrestricted}
#guard fixedHash.entryGas.admits (2^64-1)
#guard !(fixedHash.entryGas.admits (2^64))
#guard unrestrictedHash.entryGas.admits (2^256)
#guard unrestrictedHash.reading == fixedHash.reading
#guard unrestrictedHash.pretty != fixedHash.pretty
#guard High.parseWhole unrestrictedHash.pretty == some unrestrictedHash
#guard High.parseWhole ("evm-lang osaka message bogus\n" ++ hashText) == none

-- Exercise the complete document boundary, not just the packed evaluator.
private def packedFrame : Document :=
  ⟨[], .seq (.setBuffer (.apply "abi.packed_store" [.address,.address]
       [.buffer,.literal (.uint 32),.literal (.uint 7),.literal (.uint 52),.literal (.uint 9)]))
      (.apply "return" [] [.meter [.memory 30 (.const 32) (.const 40) 6]
        (.apply "evm.keccak256" [] [.apply "abi.packed_window" [.address,.address]
          [.buffer,.literal (.uint 32),.literal (.uint 40)]])]), [], .evm64⟩

#guard packedFrame.reading == "mut buffer = hex\"\";\n" ++
  "buffer = abi.packed_store<address, address>(buffer, 32, 7, 52, 9);\n" ++
  "return evm.keccak256(abi.packed_window<address, address>(buffer, 32, 40))"
#guard High.parseWhole packedFrame.pretty == some packedFrame
#guard (packedFrame.located false).spans.map Span.path == (packedFrame.located true).spans.map Span.path
#guard (High.parseWhole (High.header ++ "\nreturn abi.packed_window<bytes>(hex\"\", 0, 1)")).isNone
#guard (High.parseWhole (High.header ++ "\nreturn abi.packed_store<address>(hex\"\", 0)")).isNone

-- Canonical expression joining must reconstruct binding identity, even
-- when independent arms reuse the same printed local number.
private def joinedValue (n : Nat) :=
  Expr.bind false [some n] (.meter [.fixed 3] (.apply "evm.callvalue" [] []))
    (.bind false [some (n+1)] (.apply "+" [] [.literal (.uint 1),.var n])
      (.apply "return" [] [.apply "pack_bytes" [.uint 256] [.var (n+1)]]))

private def bothArms : Document :=
  {functions := [],body := .branch (.literal (.boolean true)) (joinedValue 0) (joinedValue 0)}

#guard bothArms.pretty.contains "@inline x1 = (1 + @use(x0))"
#guard bothArms.reading.contains "return pack_bytes<uint256>((1 + evm.callvalue()))"
#guard parseWhole bothArms.pretty == some bothArms
#guard (parseRaw (bothArms.pretty.replace "@use(x0)" "x0")).isNone
#guard (parseRaw (bothArms.pretty.replace "@inline x1" "let x1")).isNone
#guard (bothArms.located true).spans.map Span.path == (bothArms.located false).spans.map Span.path

private def expressionSpan? (d : Document) (path : Path) : Option String := do
  let (a,b) := d.projections
  let src ← a.spans.find? (·.path == path)
  let dst ← b.spans.find? (·.path == path)
  guard (src.first < src.past && dst.first < dst.past)
  String.fromUTF8? (b.text.toUTF8.extract dst.first dst.past)

#guard expressionSpan? bothArms [0,1,0,0] == some "evm.callvalue()"
#guard expressionSpan? bothArms [0,2,1,0] == some "(1 + evm.callvalue())"

private def bindingUse (body : Expr) : Document :=
  {functions := [],body := .bind false [some 0] (.apply "evm.callvalue" [] []) body}

#guard !(bindingUse (.apply "+" [] [.var 0,.var 0])).pretty.contains "@inline"
#guard !(bindingUse (.seq (.literal .unit) (.var 0))).pretty.contains "@inline"
#guard !(bindingUse (.branch (.literal (.boolean true)) (.var 0) (.literal (.uint 1)))).pretty.contains "@inline"
#guard !(bindingUse (.apply "+" [] [.apply "evm.gas" [] [],.var 0])).pretty.contains "@inline"
#guard !(bindingUse (.apply "+" [] [.var 0,.literal (.uint 1)])).reading.contains "let x0"

private def bulkMove : Document := {
  functions := []
  body := .bind true [some 0,some 1,some 2] (.tuple [.literal (.uint 0),.literal (.uint 1),.literal (.uint 2)])
    (.bind false [some 3,some 4,some 5] (.tuple [.var 0,.var 1,.var 2])
      (.seq (.assign 0 (.var 3)) (.seq (.assign 1 (.var 4)) (.seq (.assign 2 (.var 5))
        (.apply "stop" [] []))))) }

#guard bulkMove.reading.contains "let (x3..x5) = (x0..x2);\nset x0..x2 = x3..x5;"
#guard parseWhole bulkMove.pretty == some bulkMove
#guard (parse "set x1..x3 = x2..x4;\nstop").isNone
#guard (parse "set x1..x3 = x4..x7;\nstop").isNone
#guard (parse "let (x0..x9999999) = ();\nstop").isNone
#guard (parse "loop -> (uint256*9999999) {\n  continue\n}").isNone

-- Round trip the complete charged frame and its old-buffer dependency.
private def frameDoc (copied : Bool) (message : Octets) : Option Document := do
  let charges := List.replicate ((ErrorSyntax.roles copied).length + 1) [[Fee.fixed 3]]
  let f : ErrorSyntax.Frame := ⟨19,copied,message,charges⟩
  return {functions := [],body := ← f.expand}

#guard [true,false].all fun copied =>
  [[],[65,66],[0,255],List.replicate 37 42].all fun msg =>
    (frameDoc copied msg).any fun d =>
      d.pretty.contains "@frame(x19)" && d.reading.contains "revert abi.error_" &&
      !d.reading.contains "@gas" && parseWhole d.pretty == some d &&
      (d.located true).spans.map Span.path == (d.located false).spans.map Span.path

#guard (frameDoc true [65]).any fun d =>
  (parseRaw (d.pretty.replace "@reload " "@delta ")).isNone &&
  (parseRaw (d.pretty.replace "abi.error_copy" "abi.error_words")).isNone
