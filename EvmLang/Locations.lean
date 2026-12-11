import EvmLang.Text

namespace EvmLang

inductive Role where
  | statement | resource | value
  deriving Repr, DecidableEq, BEq

def Role.name : Role → String
  | .statement => "statement" | .resource => "resource" | .value => "value"

/-- Node identity is a typed statement ordinal and a role. All ranges are
    half-open UTF-8 byte offsets in this exact canonical text. -/
structure Occurrence where
  step : Nat
  role : Role
  first : Nat
  past : Nat
  deriving Repr, DecidableEq, BEq

private def locate (step offset : Nat) : List (List String) → List Occurrence
  | [] => []
  | row::rows => Id.run do
    let text := String.intercalate " " row
    let stop := offset+text.utf8ByteSize
    let whole : Occurrence := ⟨step,.statement,offset,stop⟩
    let children := match row with
      | ["charge",n] => [⟨step,.resource,offset+7,offset+7+n.utf8ByteSize⟩]
      | op::"gas"::n::args =>
        let first := offset+op.utf8ByteSize+5
        let resource : Occurrence := ⟨step,.resource,first,first+n.utf8ByteSize⟩
        if args.isEmpty then [resource] else [resource,⟨step,.value,resource.past+1,stop⟩]
      | _ => []
    return whole :: children ++ locate (step+1) (stop+1) rows

structure Printed where
  text : String
  occurrences : List Occurrence

def printLocated (p : Program) : Printed :=
  ⟨pretty p,locate 0 (header.utf8ByteSize+1) p.rows⟩

@[simp] theorem parse_printLocated (p : Program) : parseWhole (printLocated p).text = some p :=
  parse_pretty p

end EvmLang
