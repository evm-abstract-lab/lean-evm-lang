import EvmLang

open EvmLang

/-- Read a complete canonical expression document from stdin. Print the
    canonical version 1 text, with no trailing newline, on success. -/
def main : IO UInt32 := do
  let input ← (← IO.getStdin).readToEnd
  let some normalized := Pure.normalize input | do
    IO.eprintln "Expression document rejected (syntax, type, bounds or tool budget)."
    return 1
  (← IO.getStdout).putStr normalized
  return 0
