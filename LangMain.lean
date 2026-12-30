import EvmLang

open EvmLang High EvmSemantics

private def help : IO UInt32 := do
  IO.eprintln "Usage: lake env lean --run LangMain.lean (check | show | admit GAS | run GAS [CALLDATA_HEX]) < file.evm"
  return 2

/-- A reproducible, explicitly chosen demonstration world. Applications
    supply their own Input through the Lean API. No network or source code
    is used. Tool budgets are not part of the semantics. -/
private def runSample (d : Document) (gas : Nat) (calldata : Octets) : IO UInt32 := do
  unless d.entryGas.admits gas do
    IO.eprintln s!"Entry gas outside {d.entryGas.name}. No EVM outcome."
    return 2
  if gas > 30000000 || calldata.length > 131072 then
    IO.eprintln "Demo input exceeds tool budget. No EVM outcome."
    return 2
  let i : Input := {
    environment := { (default : ExecutionEnv) with
      address := 90, codeAddr := 90, permitStateMutation := true,
      calldata := ⟨calldata.toArray⟩ }
    accounts := .empty, substate := .empty, gas }
  let some result := d.preview i 100000 4194304 | do
    IO.eprintln "Pure allocation budget exceeded. No EVM outcome."
    return 2
  match result.status with
  | .incomplete =>
    IO.eprintln "Transition budget exhausted. No EVM outcome."
    return 2
  | .stuck =>
    IO.eprintln "Stuck expression. Check operation preconditions."
    return 1
  | .finished =>
    let frame := result.state.evm
    IO.println s!"{repr frame.halt}   gas={frame.gasAvailable}   events={result.events.length}"
    IO.println ("0x" ++ String.ofList (hexChars frame.hReturn.data.toList))
    return 0

def main (args : List String) : IO UInt32 := do
  let text ← (← IO.getStdin).readToEnd
  let some d := High.parseWhole text | do
    IO.eprintln "Rejected. Expected canonical evm-lang Osaka text with valid scopes and types, no trailing LF."
    return 1
  match args with
  | ["check"] =>
    IO.println "Accepted language file. Source equivalence requires a separate base proof."
    return 0
  | ["admit", amount] =>
    let some gas := amount.toNat? | return ← help
    let ok := d.entryGas.admits gas
    IO.println s!"{d.entryGas.name} {if ok then "accepted" else "rejected"}"
    return if ok then 0 else 1
  | ["show"] =>
    IO.println d.reading
    return 0
  | "run"::amount::xs =>
    let some gas := amount.toNat? | return ← help
    let [hex] := if xs.isEmpty then [""] else xs | return ← help
    let some data := parseHexChars hex.toList | return ← help
    runSample d gas data
  | _ => help
