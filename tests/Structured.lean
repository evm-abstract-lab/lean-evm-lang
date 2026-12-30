import EvmLang
open EvmLang High EvmSemantics

private def layout : PackedLayout :=
  ⟨[("left",.uint 112),("middle",.uint 112),("right",.uint 32)]⟩

#guard layout.valid && (layout.select "unknown" false).isNone
#guard !(PackedLayout.valid ⟨[("x",.uint 128),("x",.uint 128)]⟩)
#guard expandName "field.middle.at1" == "field.at1"
#guard expandName "slot.mapping.balances" == "slot.mapping"
#guard expandName "evm.sload.balances" == "evm.sload.balances"
#guard (High.parseWhole (High.header ++ "\nevm.sload.balances(0);\nstop")).isNone

private def named : Option Document := do
  let slot ← Location.expand (.mapping "balances" (.root (.literal (.uint 3))) (.literal (.uint 9)))
  let old := Expr.apply "evm.sload" [] [slot]
  let value ← layout.field "middle" (.var 0)
  let changed ← layout.withField "right" (.var 0) value
  return ⟨[],.bind false [some 0] old (.seq (.apply "evm.sstore" [] [slot,changed])
    (.apply "stop" [] [])),[],.evm64⟩

#guard (named.bind Document.exportText).isSome
#guard ((named.bind Document.exportText).bind High.parseWhole) == named

private def huge : String :=
  High.header ++ "\nreturn exact.zeros(length(999999999999999999999999999999))"

private def env : Input := {
  environment := {(default : ExecutionEnv) with address := 90, codeAddr := 90}
  accounts := .empty, substate := .empty, gas := 1000 }

#guard (High.parseWhole huge).any (fun d => (d.preview env 100 4096).isNone)

-- The parser and static checker succeed without a runtime proof of bounds.
-- Violating a strict operation is distinct from a revert or out of gas.
#guard (High.parseWhole (High.header ++ "\nreturn slice(hex\"01\", 2, 0)")).any
  (fun d => decide ((d.run env 50).status = .stuck))

example : High.parseWhole "evm-lang osaka message evm64\n@gas(2, 2, 0) stop" =
    some ⟨[],.meter [.fixed 2,.fixed 2,.fixed 0] (.apply "stop" [] []),[],.evm64⟩ := by
  decide +kernel
