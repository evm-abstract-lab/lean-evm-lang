import EvmLang.Expressions

namespace EvmLang.Pure
open EvmSemantics

/-- Canonical expression syntax has a distinct header. The version 1
    verifier never silently interprets a different grammar as a certificate. -/
def header : String := "evm-lang/2 osaka pure"

private def fieldText : Field → String
  | .uint n => "uint" ++ n.repr
  | .sint n => "int" ++ n.repr
  | .boolean => "bool"
  | .address => "address"
  | .fixed n => "bytes" ++ n.repr
  | .tail => "bytes"

-- Read canonical decimal digits directly on lists. Like splitting on LF
-- below, this remains reducible in a kernel replay of the supplied text.
private def decimal (s : String) : Option Nat := do
  let chars := s.toList
  guard (!chars.isEmpty && chars.all Char.isDigit)
  return chars.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0

private def signedDecimal (s : String) : Option Int := do
  match s.toList with
  | '-'::cs => return -Int.ofNat (← decimal (String.ofList cs))
  | _ => return Int.ofNat (← decimal s)

private def asField (s : String) : Option Field := do
  if s == "bool" then return .boolean
  if s == "address" then return .address
  if s == "bytes" then return .tail
  if s.startsWith "uint" then return .uint (← decimal (s.drop 4).toString)
  if s.startsWith "int" then return .sint (← decimal (s.drop 3).toString)
  if s.startsWith "bytes" then return .fixed (← decimal (s.drop 5).toString)
  none

private def layout (fields : List Field) : String :=
  "<" ++ String.intercalate ", " (fields.map fieldText) ++ ">"

private def binaryOps : List (String × Op) :=
  [("+",.add),("-",.sub),("*",.mul),("/",.div),("%",.mod),("&",.bitAnd),("|",.bitOr),
   ("^",.bitXor),("<<",.shl),(">>",.shr),("==",.equal),("!=",.ne),("<",.lt),(">",.gt),
   ("++",.concat)]

private def namedOps : List (String × Op) :=
  [("evm.addmod",.addmod),("evm.mulmod",.mulmod),("evm.exp",.exp),("evm.not",.bitNot),
   ("evm.byte",.byteAt),("evm.clz",.clz),("evm.sdiv",.sdiv),("evm.smod",.smod),
   ("evm.sar",.sar),("evm.slt",.slt),("evm.sgt",.sgt),("evm.signextend",.signextend),
   ("slice",.slice),("slice_zero_padded",.padded),("slice_clamped",.clamped),
   ("with_bytes",.replace)]

private def opName : Op → String
  | .packBits fs => "pack_bits" ++ layout fs
  | .unpackBits fs => "unpack_bits" ++ layout fs
  | .packBytes fs => "pack_bytes" ++ layout fs
  | .unpackBytes fs => "unpack_bytes" ++ layout fs
  | op => ((namedOps.find? (fun pair => decide (pair.2 = op))).map Prod.fst).getD ""

private def bindingName (n : Nat) : String := "x" ++ n.repr

private def literalText : Scalar → String
  | .uint v => v.toNat.repr
  | .sint v => "int256(" ++ toString v.toSignedNat ++ ")"
  | .boolean b => toString b
  | .bytes xs => "hex\"" ++ String.ofList (hexChars xs) ++ "\""
  -- Reserved in this older dialect. Its parser rejects the newer literals.
  | .length n => "length(" ++ n.repr ++ ")"
  | .reply ok data =>
    "reply_literal(" ++ toString ok ++ ", hex\"" ++ String.ofList (hexChars data) ++ "\")"
  | .unit => "()"

private def infixText (a op b : String) := "(" ++ a ++ " " ++ op ++ " " ++ b ++ ")"

mutual

def Expr.pretty : Expr → String
  | .literal v => literalText v
  | .localVar name => bindingName name
  | .binding names value body =>
    let lhs := names.map fun n => (n.map bindingName).getD "_"
    "let (" ++ String.intercalate ", " lhs ++ ") = " ++ value.pretty ++ "; " ++ body.pretty
  | .branch cond yes no =>
    "if " ++ cond.pretty ++ " { " ++ yes.pretty ++ " } else { " ++ no.pretty ++ " }"
  | .andThen a b => infixText a.pretty "&&" b.pretty
  | .orElse a b => infixText a.pretty "||" b.pretty
  | .call op args =>
    let names := prettyArgs args
    match binaryOps.find? (fun pair => decide (pair.2 = op)), names with
    | some (symbol, _), [a,b] => infixText a symbol b
    | _, _ => opName op ++ "(" ++ String.intercalate ", " names ++ ")"
termination_by structural e => e

private def prettyArgs : List Expr → List String
  | [] => []
  | expr::rest => expr.pretty :: prettyArgs rest
termination_by structural args => args

end

def Document.pretty (d : Document) : String :=
  let costs := d.charges.map (fun n => "charge " ++ n.repr)
  let keyword := if d.revert then "revert" else "return"
  let last := keyword ++ " gas " ++ d.terminalCost.repr ++ " " ++ d.result.pretty
  String.intercalate "\n" (header :: costs ++ [last])

private abbrev Tokens := List String
private abbrev Parser (α : Type) := Tokens → Option (α × Tokens)

private def tokenize (s : String) : Tokens := Id.run do
  let mut result : List String := []
  let mut word := ""
  for c in s.toList do
    if c.isWhitespace || "(){},;<>".toList.contains c then
      unless word.isEmpty do
        result := word :: result
        word := ""
      unless c.isWhitespace do result := String.singleton c :: result
    else word := word.push c
  unless word.isEmpty do result := word :: result
  return result.reverse

private def expect (symbol : String) (tokens : Tokens) : Option Tokens := do
  let x::xs := tokens | none
  guard (x == symbol)
  return xs

private def separated {α : Type} (item : Parser α) (close : String) :
    Nat → Parser (List α)
  | 0, _ => none
  | fuel+1, xs => do
    if xs.head? == some close then return ([], xs.drop 1)
    let (value, rest) ← item xs
    let sep::tail := rest | none
    if sep == close then return ([value], tail)
    guard (sep == "," && tail.head? != some close)
    let (values, final) ← separated item close fuel tail
    return (value :: values, final)

private def atom {α : Type} (readValue : String → Option α) : Parser α := fun tokens => do
  let s::rest := tokens | none
  return (← readValue s, rest)

private def variableName (s : String) : Option Nat := do
  guard (s.startsWith "x")
  decimal (s.drop 1).toString

private def binder (s : String) : Option (Option Nat) :=
  if s == "_" then some none else some <$> variableName s

private def parseOp (name : String) (tokens : Tokens) : Option (Op × Tokens) := do
  if let some op := namedOps.lookup name then return (op, tokens)
  let start ← expect "<" tokens
  let (fields, rest) ← separated (atom asField) ">" (start.length + 1) start
  let op ← match name with
    | "pack_bits" => some (.packBits fields : Op)
    | "unpack_bits" => some (.unpackBits fields : Op)
    | "pack_bytes" => some (.packBytes fields : Op)
    | "unpack_bytes" => some (.unpackBytes fields : Op)
    | _ => none
  return (op, rest)

private def parseAtom (s : String) : Option Expr := do
  if s == "true" then return .literal (.boolean true)
  if s == "false" then return .literal (.boolean false)
  if s.startsWith "hex\"" && s.endsWith "\"" then
    let bs ← parseHexChars (((s.drop 4).dropEnd 1).toString.toList)
    return .literal (.bytes bs)
  if let some n := variableName s then return .localVar n
  let n ← decimal s
  guard (n < UInt256.size)
  return .literal (.uint (UInt256.ofNat n))

private def parseInfix (parse : Parser Expr) (tokens : Tokens) : Option (Expr × Tokens) := do
  let (a, rest) ← parse tokens
  let op::xs := rest | none
  let (symbol, tail) := if (op == "<" || op == ">") && xs.head? == some op then
      (op ++ op, xs.drop 1) else (op, xs)
  let (b, stop) ← parse tail
  let final ← expect ")" stop
  if symbol == "&&" then return (.andThen a b, final)
  if symbol == "||" then return (.orElse a b, final)
  return (.call (← binaryOps.lookup symbol) [a,b], final)

/-- Every recursive parse consumes a token. The parser uses the finite
    token count as a depth bound. It has no relation to the program's gas. -/
private def expression : Nat → Parser Expr
  | 0, _ | _, [] => none
  | fuel+1, s::tokens => do
    let parse := expression fuel
    match s with
    | "let" =>
      let start ← expect "(" tokens
      let (names, rest) ← separated (atom binder) ")" (start.length+1) start
      let (value, tail) ← parse (← expect "=" rest)
      let (body, final) ← parse (← expect ";" tail)
      return (.binding names value body, final)
    | "if" =>
      let (cond, rest) ← parse tokens
      let (yes, tail) ← parse (← expect "{" rest)
      let start ← expect "else" (← expect "}" tail)
      let (no, stop) ← parse (← expect "{" start)
      return (.branch cond yes no, ← expect "}" stop)
    | "(" =>
      if let ")"::tail := tokens then return (.literal .unit, tail)
      parseInfix parse tokens
    | "int256" =>
      let n::xs ← expect "(" tokens | none
      let value ← signedDecimal n
      guard (-(2^255 : Int) ≤ value && value < (2^255 : Int))
      return (.literal (.sint (UInt256.ofSignedInt value)), ← expect ")" xs)
    | _ =>
      if let some value := parseAtom s then return (value, tokens)
      let (op, rest) ← parseOp s tokens
      let start ← expect "(" rest
      let (args, final) ← separated parse ")" (start.length+1) start
      return (.call op args, final)

private def rows : List String → Option Document
  | [] => none
  | row::rest => do
    match tokenize row with
    | ["charge", n] =>
      let tail ← rows rest
      return {tail with charges := (← decimal n) :: tail.charges}
    | keyword::"gas"::cost::tokens =>
      guard (rest.isEmpty && (keyword == "return" || keyword == "revert"))
      guard (tokens.length ≤ 2048)
      let (result, []) ← expression (min 128 (tokens.length+1)) tokens | none
      return ⟨[], ← decimal cost, keyword == "revert", result⟩
    | _ => none

/-- Resource limits of the front-end tool. A rejected input has no
    interpretation as a *new* failure in the represented EVM program. -/
def materializationBudget : Nat := 65536

private def readDocument (text : String) : Option Document := do
  guard (text.utf8ByteSize ≤ 262144)
  let h::tail := (text.toList.splitOn '\n').map String.ofList | none
  guard (h == header && tail.length ≤ 4097)
  let doc ← rows tail
  guard (doc.pretty == text)
  -- Check before calling the unbounded reference semantics. In particular
  -- never allocate a padded slice of length 2^256-1 from untrusted text.
  guard (doc.result.closedWith (some materializationBudget)).isSome
  return doc

/-- Full-file parsing requires canonical spelling, type checking of all
    branches, and a successful closed derivation at every executed use. -/
def parseWhole (text : String) : Option Document := do
  let doc ← readDocument text
  guard (doc.pretty == text && doc.lower.isSome)
  return doc

theorem canonical {text : String} {d : Document} (ok : parseWhole text = some d) :
    d.pretty = text ∧ ∃ p, d.lower = some p := by
  unfold parseWhole at ok
  cases h : readDocument text with
  | none => simp [h] at ok
  | some parsed =>
    by_cases valid : parsed.pretty = text ∧ parsed.lower.isSome = true
    · simp [h, guard, valid] at ok
      subst d
      simpa [Option.isSome_iff_exists] using valid
    · simp [h, guard, valid] at ok
      cases ok

theorem reparse {text : String} {d : Document} (ok : parseWhole text = some d) :
    parseWhole d.pretty = some d := by
  rw [(canonical ok).1]
  exact ok

/-- Reparse and compare the executable core at the public printing boundary.
    Rejection leaves the producer with no formal expression text to publish. -/
def Document.printChecked (d : Document) : Option String := do
  let actual ← parseWhole d.pretty
  let p ← d.lower
  guard (decide (actual.lower = some p))
  return d.pretty

theorem Document.printChecked_sound {d : Document} {text : String}
    (ok : d.printChecked = some text) :
    ∃ actual p, parseWhole text = some actual ∧ actual.lower = some p ∧ d.lower = some p ∧
      ∀ entry, actual.run entry = d.run entry := by
  unfold printChecked at ok
  cases hp : d.lower with
  | none => cases ha : parseWhole d.pretty <;> simp [hp, ha] at ok
  | some p =>
    cases ha : parseWhole d.pretty with
    | none => simp [hp, ha] at ok
    | some a =>
      by_cases same : a.lower = some p
      · simp [hp, ha, same, guard] at ok
        subst text
        exact ⟨a, p, ha, same, rfl, fun entry => by simp [Document.run, hp, same]⟩
      · simp [hp, ha, same, guard] at ok
        cases ok

/-- Normalize a checked expression document to a canonical frame program
    without access to source bytecode, an HIR object or external metadata. -/
def normalize (text : String) : Option String := do
  let d ← parseWhole text
  return EvmLang.pretty (← d.lower)

theorem normalize_sound {text normalized : String} (ok : normalize text = some normalized) :
    ∃ d p, parseWhole text = some d ∧ d.lower = some p ∧
      EvmLang.parseWhole normalized = some p ∧
      ∀ entry, d.run entry = some (p.run entry) := by
  unfold normalize at ok
  cases hd : parseWhole text with
  | none => simp [hd] at ok
  | some d =>
    obtain ⟨p, hp⟩ := (canonical hd).2
    simp [hd, hp] at ok
    subst normalized
    exact ⟨d, p, rfl, hp, Document.lower_correct hp⟩

end EvmLang.Pure
