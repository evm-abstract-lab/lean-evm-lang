import EvmLang.Codec

open EvmLang EvmLang.High

private def parse (body : String) := High.parseRaw (High.header ++ "\n" ++ body)

private def fixedHash : High.Document :=
  ⟨[], .meter [.fixed 3, .fixed 2, .memory 30 (.const 0) (.const 32) 6,
     .fixed 2, .fixed 3, .fixed 3, .fixed 2, .fixed 0]
    (.apply "return" [] [.apply "evm.keccak256" []
      [.apply "bytes.zeros" [] [.literal (.uint 32)]]]), []⟩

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
#guard (parse "loop -> never {\n    continue\n}").isSome
#guard (parse "evm.sstore(slot.mapping(2, evm.caller()), 1);\nstop").isSome
#guard (parse "if ((x0 >= 2) && (x1 != 0)) {\n    return hex\"\"\n} else {\n    revert hex\"1234\"\n}").isSome
#guard (parse "(x0 << 1, x1)").isNone
#guard (parse "((x0 << 1), (x1 >> 2), int256(-2), length(4))").isSome
#guard (parse "return {\n    let x0 = hex\"00\";\n    x0\n}").isSome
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
