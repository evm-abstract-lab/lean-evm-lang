import EvmLang.Inline
import EvmLang.ErrorSyntax
import EvmLang.Native

/-!
Canonical structured syntax and a lossless printing boundary.

The reading and archival renderings consume *one* stream of marked pieces.
Reading retains all child identities, including moved single-use values.
The reading alone is intentionally not an input to the formal parser.
All positions below count UTF-8 bytes, with an exclusive upper bound.
-/
namespace EvmLang.High
open EvmSemantics

def headerFor (policy : EntryGas) := "evm-lang osaka message " ++ policy.name

def header := headerFor .evm64

private def localName (n : Nat) := "x" ++ n.repr
private def funName (n : Nat) := "f" ++ n.repr

private def kindName : Ty → String
  | .number => "uint256"
  | .length => "length"
  | .boolean => "bool"
  | .bytes => "bytes"
  | .view => "BufferView"
  | .reply => "CallResult"
  | .unit => "unit"

private def fieldName : Field → String
  | .uint w => "uint" ++ w.repr
  | .sint w => "int" ++ w.repr
  | .boolean => "bool"
  | .address => "address"
  | .fixed n => "bytes" ++ n.repr
  | .tail => "bytes"

private def layout (fields : List Field) : String :=
  if fields.isEmpty then "" else "<" ++ String.intercalate ", " (fields.map fieldName) ++ ">"

/-- Short unsigned operands stay decimal. Larger words use the minimal
    lowercase hexadecimal spelling, including odd digit counts. -/
private def uintLiteral (n : UInt256) : String :=
  if n.toNat < 65536 then n.toNat.repr
  else String.ofList ('0' :: 'x' :: Nat.toDigits 16 n.toNat)

private def literal : Scalar → String
  | .uint n => uintLiteral n
  | .sint n => "int256(" ++ toString n.toSignedNat ++ ")"
  | .bytes bs => "hex\"" ++ String.ofList (hexChars bs) ++ "\""
  | .boolean b => toString b
  | .length n => "length(" ++ n.repr ++ ")"
  | .reply ok data =>
    "reply_literal(" ++ toString ok ++ ", hex\"" ++ String.ofList (hexChars data) ++ "\")"
  | .view p n => "view_literal(" ++ p.toNat.repr ++ ", " ++ n.toNat.repr ++ ")"
  | .unit => "()"

private def operand : Operand → String
  | .const n => n.repr
  | .var n => localName n

private def fee : Fee → String
  | .fixed n => n.repr
  | .amount n => "amount(" ++ operand n ++ ")"
  | .memory base p n per =>
    "memory(" ++ String.intercalate ", " [base.repr, operand p, operand n, per.repr] ++ ")"
  | .returnRange base a b n rate =>
    "reply_range(" ++ String.intercalate ", " [base.repr, operand a, operand b, operand n, rate.repr] ++ ")"
  | .accountRange base a b n rate =>
    "account_range(" ++ String.intercalate ", " [base.repr, operand a, operand b, operand n, rate.repr] ++ ")"
  | .ranges base a b n rate =>
    "ranges(" ++ String.intercalate ", " [base.repr, operand a, operand b, operand n, rate.repr] ++ ")"
  | .exponent base power => "exponent(" ++ base.repr ++ ", " ++ operand power ++ ")"
  | .branch v a b => "branch(" ++ String.intercalate ", " [localName v, a.repr, b.repr] ++ ")"

private def binary := ["+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>",
  "==", "!=", "<", ">", "<=", ">=", "++"]

/-- The main expression has path [0]. Declaration bodies have paths [1],
    [2], ... in source order. Append the zero-based child index to descend.
    Identical computations at different positions have different paths. -/
abbrev Path := List Nat

inductive Piece where
  | visible (text : String)
  | hidden (text : String)
  | binder (text : String)
  | delimiter (text : String)
  | reference (n : Nat)
  | skipBinders (n : Nat)
  | focus
  | save (id : Nat) (text : String)
  | restore (text : String)
  | split (full visible : String) (width : Nat)
  | enter (path : Path)
  | leave (path : Path)
  deriving Repr, DecidableEq

def Piece.text (formal : Bool) : Piece → String
  | .visible s => s
  | .binder s | .delimiter s => s
  | .reference n => localName n
  | .hidden s | .save _ s | .restore s => if formal then s else ""
  | .split a b _ => if formal then a else b
  | .enter _ | .leave _ | .skipBinders _ | .focus => ""

/-- Joining two already printed subtrees is constant time. Flatten once
    with an explicit work list; deeply nested bindings do not repeatedly copy
    the text or positions of their continuation. -/
private inductive Tape where
  | chunk (items : List Piece)
  | pair (left right : Tape)

private instance : Append Tape := ⟨Tape.pair⟩

private def Tape.weight : Tape → Nat
  | .chunk _ => 1
  | .pair left right => left.weight+right.weight+1

private def flattenWork : Nat → List Tape → List Piece → List Piece
  | 0, _, out => out.reverse
  | _+1, [], out => out.reverse
  | fuel+1, .chunk items::rest, out => flattenWork fuel rest (items.reverseAux out)
  | fuel+1, .pair left right::rest, out => flattenWork fuel (left::right::rest) out

private def flatten (t : Tape) := flattenWork t.weight [t] []

private def intercalate (sep : Tape) : List Tape → Tape
  | [] => .chunk []
  | h::t => t.foldl (fun acc next => acc ++ sep ++ next) h

private def resultType (ks : List Ty) : Piece :=
  match ks with
  | [] => .hidden " -> never"
  | [.unit] => .hidden " -> unit"
  | [k] => .visible (" -> " ++ kindName k)
  | _ =>
    if 3 ≤ ks.length && ks.length ≤ 128 && ks.all (· == .number) then
      .visible (" -> (uint256*" ++ ks.length.repr ++ ")")
    else .visible (" -> (" ++ String.intercalate ", " (ks.map kindName) ++ ")")

private def visibleText (text : String) : Tape := .chunk [.visible text]

/-- A chain of guards can contain hundreds of nested blocks. Bound the
    whitespace per line independently of the nesting limit of the parser. -/
private def deeperIndent (indent : String) : String :=
  if indent.utf8ByteSize < 16 then indent ++ "  " else indent

private def brace (indent : String) (body : Tape) : Tape :=
  visibleText ("{\n" ++ deeperIndent indent) ++ body ++ visibleText ("\n" ++ indent ++ "}")

private def infixTape (op : String) (a b : Tape) : Tape :=
  visibleText "(" ++ a ++ visibleText (" " ++ op ++ " ") ++ b ++ visibleText ")"

private def application (op : String) (args : List Tape) : Tape :=
  visibleText (op ++ "(") ++ intercalate (visibleText ", ") args ++ visibleText ")"

private def primitive (name : String) (fields : List Field) (args : List Tape) : Tape :=
  match fields, args with
  | [], [a, b] => if binary.contains name then infixTape name a b else application name args
  | [], [a] =>
    if name == "return" || name == "revert" then visibleText (name ++ " ") ++ a
    else application name args
  | [], [] =>
    if name == "stop" || name == "invalid" then visibleText name else application name args
  | _, _ => application (name ++ layout fields) args

/-- Inclusive local ranges are only a spelling of existing variables. -/
private def maxRun := 128

private def rangeText (start size : Nat) :=
  localName start ++ ".." ++ localName (start+size-1)

private def consecutive? (ids : List (Option Nat)) : Option Nat := do
  let some n :: _ := ids | none
  guard (3 ≤ ids.length && ids.length ≤ maxRun)
  guard (ids == (List.range ids.length).map (fun i => some (n+i)))
  return n

private def bindNames (ns : List (Option Nat)) : String :=
  if let some n := consecutive? ns then "(" ++ rangeText n ns.length ++ ")" else
  match ns.map (fun k => (k.map localName).getD "_") with
  | [name] => name
  | names => "(" ++ String.intercalate ", " names ++ ")"

/-- Count a run of adjacent local moves. The sources and destinations
    must both increase by one. A packet never spans a metered expression. -/
private def moveCount (dst src : Nat) : Nat → Expr → Nat
  | k+1, .seq (.assign a (.var b)) more =>
    if dst == a && src == b then 1 + moveCount (dst+1) (src+1) k more else 0
  | _, _ => 0

private def transfer? (a b : Expr) : Option (String × Nat) := do
  let .assign dst (.var src) := a | none
  let count := 1 + moveCount (dst+1) (src+1) (maxRun-1) b
  guard (3 ≤ count && (dst+count ≤ src || src+count ≤ dst))
  return ("set " ++ rangeText dst count ++ " = " ++ rangeText src count, count)

/-- Keep child identities for tuple positions carried by the same range. -/
private def tupleRange? (path : Path) (xs : List Expr) : Option Tape := do
  let start ← consecutive? (xs.map (fun | .var n => some n | _ => none))
  let pieces := (List.range xs.length).map fun i =>
    Tape.chunk [.enter (i::path),.visible (if i == 0 then rangeText start xs.length else ""),.leave (i::path)]
  return visibleText "(" ++ intercalate (.chunk []) pieces ++ visibleText ")"

private def elseIf : Expr → Bool
  | .meter _ e => elseIf e
  | .branch _ (.literal .unit) _ | .branch _ _ (.literal .unit) => false
  | .branch .. => true
  | _ => false

private def immediateExit : Expr → Bool
  | .meter _ e => immediateExit e
  | .apply "revert" [] [.literal (.bytes [])] | .apply "invalid" [] [] | .apply "stop" [] [] => true
  | _ => false

private def arm (indent : String) (e : Expr) (t : Tape) : Tape :=
  if immediateExit e then visibleText "{ " ++ t ++ visibleText " }" else brace indent t

/-- The cursor of a Solidity-style byte image denotes exactly bytes
    [64,96), padded on the right. It makes no allocation assumption. -/
private def cursor? (path : Path) (name : String) (fs : List Field) (args : List Expr) : Option Tape := do
  guard (name == "unpack_bytes" && fs == [.uint 256])
  let [.apply "slice_zero_padded" [] [.buffer,.literal (.uint p),.literal (.uint n)]] := args | none
  guard (p == 64 && n == 32)
  let q := 0::path
  return .chunk [.enter q,.visible "abi.cursor(",.enter (0::q),.visible "buffer",.leave (0::q),
    .enter (1::q),.leave (1::q),.enter (2::q),.leave (2::q),.visible ")",.leave q]

/-- The literal at the message position of an error window is still a
    byte string. ASCII has no escapes. Keep hexadecimal syntax for quotes,
    backslashes, metadata markers, control bytes and non-ASCII payloads. -/
private def asciiByte (n : Nat) : Bool :=
  32 ≤ n && n ≤ 126 && n != 34 && n != 92 && n != 64

private def asciiPiece? (path : Path) : Expr → Option Tape
  | .literal (.bytes xs) => do
    guard (xs.all (fun b => asciiByte b.toNat))
    let text := "ascii\"" ++ String.ofList (xs.map (fun b => Char.ofNat b.toNat)) ++ "\""
    return .chunk [.enter path,.visible text,.leave path]
  | _ => none

private def chargeText (fees : List Fee) : String :=
  "@gas(" ++ String.intercalate ", " (fees.map fee) ++ ") "

private def marked (path : Path) (body : Tape) :=
  Tape.chunk [.enter path] ++ body ++ Tape.chunk [.leave path]

/- The arguments represented by a frame role retain their paths, like
    the implicit unit of a guard. They have no separate token in the file. -/
mutual
private def omittedTree (path : Path) : Expr → Tape
  | .apply _ _ args => marked path (omittedArgs path 0 args)
  | _ => marked path (.chunk [])
termination_by structural e => e

private def omittedArgs (path : Path) (i : Nat) : List Expr → Tape
  | [] => .chunk []
  | e::es => omittedTree (i::path) e ++ omittedArgs path (i+1) es
termination_by structural xs => xs
end

private def frameRole (role : String) (width : Nat) (path : Path) : Expr → Tape
  | .meter fs inner => marked path <|
    .chunk [.hidden (chargeText fs)] ++ frameRole role width (0::path) inner
  | e =>
    let children := match e with
      | .apply _ _ args => omittedArgs path 0 args
      | _ => Tape.chunk []
    marked path (children ++ .chunk [.split role "" width])

private def frameExit (op message : String) (path : Path) : Expr → Tape
  | .meter fs inner => marked path <|
    .chunk [.hidden (chargeText fs)] ++ frameExit op message (0::path) inner
  | _ =>
    let p := 0::path
    let args := visibleText (op ++ "(") ++ marked (0::p) (visibleText "buffer") ++
      marked (1::p) (.chunk []) ++ visibleText ", " ++ marked (2::p) (visibleText message) ++
      marked (3::p) (.chunk []) ++ marked (4::p) (.chunk []) ++ visibleText ")"
    marked path (visibleText "revert " ++ marked p args)

private def frameBody (op message : String) (width : Nat) (path : Path) :
    List String → Expr → Tape
  | role::roles, .bind _ _ rhs body =>
    .chunk [.focus] ++ frameRole role width (0::path) rhs ++ .chunk [.restore " "] ++
      (if roles.isEmpty then frameExit op message (1::path) body
       else marked (1::path) (frameBody op message width (1::path) roles body))
  | _, _ => .chunk []

private def frameTape? (path : Path) (e : Expr) : Option Tape := do
  let ⟨f,_⟩ ← ErrorSyntax.recognize e
  let message := if f.message.all (fun b => asciiByte b.toNat)
    then "ascii\"" ++ String.ofList (f.message.map fun b => Char.ofNat b.toNat) ++ "\""
    else literal (.bytes f.message)
  let op := ErrorSyntax.name f.copied
  let width := (op ++ "(buffer, " ++ message ++ ")").utf8ByteSize
  let roles := ErrorSyntax.roles f.copied
  return .chunk [.skipBinders roles.length,.hidden ("@frame(" ++ localName f.start ++ ") ")] ++
    frameBody op message width path roles e

private def isBlock : Expr → Bool
  | .bind .. | .seq .. => true
  | _ => false

mutual
/-- An operand that contains a sequence needs braces. A sequence at the
    root or inside an existing block simply prints one expression per line. -/
private def printExpr (path : Path) (parent : String) (single : Bool) (e : Expr)
    (carried : Nat := 0) : Tape :=
  let grouped := single && isBlock e
  let indent := if grouped then deeperIndent parent else parent
  let deeper := deeperIndent indent
  let rest := visibleText (";\n" ++ indent)
  let content : Tape := match e with
    | .literal v => visibleText (literal v)
    | .var n => Tape.chunk [.reference n]
    | .buffer => visibleText "buffer"
    | .setBuffer value => visibleText "buffer = " ++ printExpr (0::path) indent true value
    | .bind mutable names value body =>
      if let some frame := frameTape? path (.bind mutable names value body) then frame
      else
        Tape.chunk [.binder ((if mutable then "mut " else "let ") ++ bindNames names ++ " = ")] ++
          printExpr (0::path) indent true value ++ Tape.chunk [.delimiter (";\n" ++ indent)] ++
          printExpr (1::path) indent false body
    | .assign n value =>
      visibleText (localName n ++ " = ") ++ printExpr (0::path) indent true value
    | .seq a b =>
      let target := 0::path
      let marked := fun text => Tape.chunk [.enter target,.enter (0::target),.visible text,
        .leave (0::target),.leave target]
      if carried > 0 then
        marked "" ++ printExpr (1::path) indent false b (carried-1)
      else if let some (label,size) := transfer? a b then
        marked label ++ rest ++ printExpr (1::path) indent false b (size-1)
      else printExpr target indent true a ++ rest ++ printExpr (1::path) indent false b
    | .tuple xs =>
      if let some range := tupleRange? path xs then range
      else
        let args := printArgs path 0 indent false xs
        application (if xs.length < 2 then "tuple" else "") args
    | .branch cond yes no =>
      -- A passing guard evaluates to unit. Preserve the omitted child's
      -- identity at a zero-width span for both source projections.
      let omitted (i : Nat) := Tape.chunk [.enter (i::path),.leave (i::path)]
      let condition := printExpr (0::path) indent true cond ++ visibleText " "
      match yes,no with
      | .literal .unit,_ =>
        visibleText "unless " ++ condition ++ omitted 1 ++ arm indent no (printExpr (2::path) deeper false no)
      | _,.literal .unit =>
        visibleText "if " ++ condition ++ arm indent yes (printExpr (1::path) deeper false yes) ++ omitted 2
      | _,_ =>
        visibleText "if " ++ condition ++ brace indent (printExpr (1::path) deeper false yes) ++
          visibleText " else " ++ (if elseIf no then printExpr (2::path) indent true no
            else brace indent (printExpr (2::path) deeper false no))
    | .andThen a b =>
      infixTape "&&" (printExpr (0::path) indent true a) (printExpr (1::path) indent true b)
    | .orElse a b =>
      infixTape "||" (printExpr (0::path) indent true a) (printExpr (1::path) indent true b)
    | .loop ks body =>
      Tape.chunk [.visible "loop", resultType ks, .visible " "] ++ brace indent (printExpr (0::path) deeper false body)
    | .whileDo cond body =>
      visibleText "while " ++ printExpr (0::path) indent true cond ++
        visibleText " " ++ brace indent (printExpr (1::path) deeper false body)
    | .forIn i count body =>
      visibleText ("for " ++ localName i ++ " in 0..<") ++ printExpr (0::path) indent true count ++
        visibleText " " ++ brace indent (printExpr (1::path) deeper false body)
    | .exitLoop value => visibleText "break " ++ printExpr (0::path) indent true value
    | .nextIter => visibleText "continue"
    | .builder n initial body =>
      visibleText ("build_bytes " ++ localName n ++ " = ") ++ printExpr (0::path) indent true initial ++
        visibleText " " ++ brace indent (printExpr (1::path) deeper false body)
    | .apply name fields args =>
      let message := name == "abi.error_words_window" || name == "abi.error_copy_window"
      if let some t := cursor? path name fields args then t
      else primitive name fields (printArgs path 0 indent message args)
    | .invoke n args => application (funName n) (printArgs path 0 indent false args)
    | .meter fees body =>
      (Tape.chunk [.hidden (chargeText fees)]) ++
        printExpr (0::path) indent true body
  Tape.chunk [.enter path] ++ (if grouped then brace parent content else content) ++ Tape.chunk [.leave path]
termination_by structural e

private def printArgs (path : Path) (i : Nat) (indent : String) (message : Bool) : List Expr → List Tape
  | [] => []
  | x::xs =>
    let quoted := if message && i == 2 then asciiPiece? (i::path) x else none
    let value := match quoted with
      | some t => t
      | none => printExpr (i::path) indent true x
    value :: printArgs path (i+1) indent message xs
termination_by structural xs => xs
end

private def printFunctions (index : Nat) : List Func → Tape
  | [] => .chunk []
  | f::fs =>
    let params := f.params.map fun (n, k) => localName n ++ ": " ++ kindName k
    (Tape.chunk [.visible ("fn " ++ funName f.name ++ "(" ++ String.intercalate ", " params ++ ")"),
      resultType f.result, .visible " "]) ++ brace "" (printExpr [index] "  " false f.body) ++
      visibleText "\n\n" ++ printFunctions (index+1) fs

mutual
/-- The byte builder is a reserved mutable binding in the main expression.
    Emit its empty initial value exactly once when a program uses it. -/
private def usesBuffer : Expr → Bool
  | .buffer | .setBuffer _ | .literal (.view ..) => true
  | .bind _ _ v body | .seq v body | .andThen v body | .orElse v body | .whileDo v body
  | .forIn _ v body | .builder _ v body => usesBuffer v || usesBuffer body
  | .branch cond yes no => usesBuffer cond || usesBuffer yes || usesBuffer no
  | .apply name _ args => name == "buffer.view" || argsUseBuffer args
  | .invoke _ args | .tuple args => argsUseBuffer args
  | .assign _ v | .loop _ v | .exitLoop v | .meter _ v => usesBuffer v
  | .literal _ | .var _ | .nextIter => false
termination_by structural e => e

private def argsUseBuffer : List Expr → Bool
  | [] => false
  | x::xs => usesBuffer x || argsUseBuffer xs
termination_by structural xs => xs
end

private structure Expression where
  name : Nat
  text : String := ""
  /-- Captured binders and their offsets relative to this expression. -/
  offsets : List (Nat × Nat) := []
  deriving Inhabited

private structure Plan where
  pieces : List Piece
  starts : Array Nat

/-- The canonical @inline form still evaluates the complete RHS at its
    original position. Its one @use is an ordinary variable read. Generate
    both spellings and record where the expression will appear on screen.
    Only adjacent definitions participate, so at most one prior expression
    is pending. Bound the combined cost independently of source depth. -/
private def joinExpressions (raw : List Piece) (census : Array Inline.Info) : Plan := Id.run do
  let mut index := 0
  let mut offset := 0
  let mut out := []
  let mut starts := #[]
  let mut pending : Option Expression := none
  let mut capture : Option Expression := none
  for item in raw do
    match item with
    | .skipBinders n => index := index + n
    | .binder original =>
      let info := census[index]?.getD default
      index := index+1
      if let some n := info.name then
        if info.count == 1 && capture.isNone && pending.all (fun e =>
            e.name != n && e.text.utf8ByteSize ≤ 52 && e.offsets.length < 4) then
          capture := some {name := n,offsets := [(starts.size,0)]}
          out := .save starts.size ("@inline " ++ localName n ++ " = ") :: out
          starts := starts.push 0
          continue
      out := .visible original :: out
      offset := offset + original.utf8ByteSize
    | .delimiter text =>
      if let some rhs := capture then
        pending := some rhs
        capture := none
        out := .restore text :: out
      else
        out := .visible text :: out
        offset := offset + text.utf8ByteSize
    | .visible text =>
      if let some rhs := capture then
        capture := some {rhs with text := rhs.text ++ text}
        out := .split text "" text.utf8ByteSize :: out
      else
        out := item :: out
        offset := offset + text.utf8ByteSize
    | .reference n =>
      let name := localName n
      let use := pending.filter (·.name == n)
      let formal := if use.isSome then "@use(" ++ name ++ ")" else name
      let text := (use.map (·.text)).getD name
      if let some rhs := capture then
        let nested := (use.map (·.offsets)).getD []
        let offsets := rhs.offsets ++ nested.map (fun (i,k) => (i,rhs.text.utf8ByteSize+k))
        capture := some {rhs with text := rhs.text ++ text,offsets}
        out := .split formal "" text.utf8ByteSize :: out
      else
        if let some e := use then
          for (i,k) in e.offsets do starts := starts.set! i (offset+k)
        out := .split formal text text.utf8ByteSize :: out
        offset := offset + text.utf8ByteSize
      if use.isSome then pending := none
    | _ => out := item :: out
  return ⟨out.reverse,starts⟩

private def Document.plan (d : Document) : Plan :=
  let data := if d.code.isEmpty then "" else "@code(" ++ literal (.bytes d.code) ++ ")\n"
  let start := if usesBuffer d.body || d.functions.any (fun f => usesBuffer f.body) then visibleText "mut buffer = hex\"\";\n" else Tape.chunk []
  let raw := flatten (Tape.chunk [.hidden (headerFor d.entryGas ++ "\n" ++ data)] ++ printFunctions 1 d.functions ++
    start ++ printExpr [0] "" false d.body)
  joinExpressions raw (Inline.candidates d)

private def Document.rawPieces (d : Document) := d.plan.pieces

/-- Children cons onto the reverse path in the traversal. External paths
    keep their original root-to-leaf order. A text-only caller never has to
    materialize the full list of ancestor indices at every occurrence. -/
private def forward : Piece → Piece
  | .enter p => .enter p.reverse
  | .leave p => .leave p.reverse
  | text => text

def Document.pieces (d : Document) : List Piece := d.rawPieces.map forward

def Document.render (d : Document) (formal : Bool) : String :=
  String.join (d.rawPieces.map (Piece.text formal))

theorem Document.render_pieces (d : Document) (formal : Bool) :
    String.join (d.pieces.map (Piece.text formal)) = d.render formal := by
  unfold pieces render
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  cases p <;> rfl

def Document.pretty (d : Document) := d.render true
def Document.reading (d : Document) := d.render false

/-- A reading request also needs the formal spelling for validation.
    Share synthesis of the two projections without building span tables. -/
def Document.texts (d : Document) (full : Bool) : String × String :=
  let raw := d.rawPieces
  let text := String.join (raw.map (Piece.text true))
  (text,if full then text else String.join (raw.map (Piece.text false)))

theorem Document.texts_eq (d : Document) (full : Bool) :
    d.texts full = (d.pretty, if full then d.pretty else d.reading) := rfl

/-- Keep the shared parent tails from the printer. Materializing every path
    from the root would copy a quadratic number of list cells for a chain
    of bindings. Use `path` to obtain the public root-to-node address. -/
structure Span where
  reversePath : Path
  first : Nat
  past : Nat
  deriving Repr, DecidableEq

def Span.path (s : Span) : Path := s.reversePath.reverse

structure Located where
  text : String
  spans : List Span
  deriving Repr, DecidableEq

/-- Count visible bytes in the selected projection, never reuse offsets
    from the formal document after hiding an attribute. Meter and operand
    spans can coincide in the reading while keeping distinct identities. -/
private def positions (formal : Bool) (plan : Plan) : List Span := Id.run do
  let mut resume := 0
  let mut offset := 0
  let mut stack : List Nat := []
  let mut spans : List Span := []
  for item in plan.pieces do
    match item with
    | .focus =>
      if !formal then
        resume := offset
        offset := offset + "revert ".utf8ByteSize
    | .save i text =>
      if formal then offset := offset + text.utf8ByteSize
      else
        resume := offset
        offset := plan.starts[i]?.getD offset
    | .restore text => offset := if formal then offset + text.utf8ByteSize else resume
    | .split text _ width => offset := offset + (if formal then text.utf8ByteSize else width)
    | .enter _ => stack := offset :: stack
    | .leave path =>
      if let first::rest := stack then
        spans := ⟨path, first, offset⟩ :: spans
        stack := rest
    | _ => offset := offset + (item.text formal).utf8ByteSize
  return spans.reverse

def Document.located (d : Document) (formal : Bool) : Located :=
  ⟨d.render formal, positions formal d.plan⟩

@[simp] theorem Document.located_pretty (d : Document) : (d.located true).text = d.pretty := rfl
@[simp] theorem Document.located_reading (d : Document) : (d.located false).text = d.reading := rfl

/-- Render all exported fields from a shared traversal. Its two projections
    reuse the same paths and preserve the independent byte offsets. -/
def Document.projections (d : Document) : Located × Located :=
  let p := d.plan
  (⟨String.join (p.pieces.map (Piece.text true)),positions true p⟩,
   ⟨String.join (p.pieces.map (Piece.text false)),positions false p⟩)

theorem Document.projections_exact (d : Document) : d.projections = (d.located true,d.located false) := rfl

private abbrev Tokens := List String
private abbrev Parser (α : Type) := Tokens → Option (α × Tokens)

/-- Punctuation splits adjacent tokens. Operators are space-delimited
    except that angle brackets are also field list delimiters. Canonical
    reprinting checks all whitespace, including the absence of a final LF. -/
private def tokenize (s : String) : Tokens := Id.run do
  let mut pieces : Tokens := []
  let mut current := ""
  let mut quoted := false
  for ch in s.toList do
    if quoted then
      current := current.push ch
      if ch == '"' then quoted := false
    else if ch == '"' && current == "ascii" then
      current := current.push ch
      quoted := true
    else if ch.isWhitespace || "(){},;<>:".toList.contains ch then
      unless current.isEmpty do
        pieces := current :: pieces
        current := ""
      unless ch.isWhitespace do pieces := String.singleton ch :: pieces
    else current := current.push ch
  unless current.isEmpty do pieces := current :: pieces
  return pieces.reverse

private def expect (symbol : String) (tokens : Tokens) : Option Tokens := do
  let x::xs := tokens | none
  guard (x == symbol)
  return xs

private def atom {α : Type} (f : String → Option α) : Parser α := fun tokens => do
  let s::rest := tokens | none
  return (← f s, rest)

/-- The fuel only bounds parser recursion. Budget failure rejects the
    document and cannot turn into an EVM exception. -/
private def separated {α : Type} (item : Parser α) (close : String) :
    Nat → Parser (List α)
  | 0, _ => none
  | fuel+1, tokens => do
    if tokens.head? == some close then return ([], tokens.drop 1)
    let (x, rest) ← item tokens
    let sep::tail := rest | none
    if sep == close then return ([x], tail)
    guard (sep == "," && tail.head? != some close)
    let (xs, final) ← separated item close fuel tail
    return (x::xs, final)

private def parens {α : Type} (item : Parser α) (tokens : Tokens) : Option (List α × Tokens) := do
  separated item ")" 4096 (← expect "(" tokens)

-- Explicit decimal parsing, so a literal replay can reduce inside the kernel.
private def decimal (s : String) : Option Nat := do
  let digits := s.toList
  guard (!digits.isEmpty && digits.all Char.isDigit)
  return digits.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0

private def readIndex (letter : Char) (s : String) : Option Nat := do
  let c::digits := s.toList | none
  guard (c == letter)
  decimal (String.ofList digits)

private def readLocal := readIndex 'x'
private def readFunc := readIndex 'f'

private def readRange (s : String) : Option (Nat × Nat) := do
  guard (s.utf8ByteSize ≤ 164)
  let [a,b] := s.splitOn ".." | none
  let start ← readLocal a
  let last ← readLocal b
  guard (start+2 ≤ last && last < start+maxRun)
  return (start,last+1-start)

private def readBinder (s : String) : Option (Option Nat) :=
  if s == "_" then some none else some <$> readLocal s

private def readBinders (tokens : Tokens) : Option (List (Option Nat) × Tokens) := do
  if let "("::name::")"::tail := tokens then
    let (start,n) ← readRange name
    return ((List.range n).map (fun i => some (start+i)), tail)
  if tokens.head? == some "(" then parens (atom readBinder) tokens
  else
    let (name, rest) ← atom readBinder tokens
    return ([name], rest)

private def readKind : String → Option Ty
  | "uint256" => some .number
  | "bytes" => some .bytes
  | "bool" => some .boolean
  | "length" => some .length
  | "BufferView" => some .view
  | "CallResult" => some .reply
  | "unit" => some .unit
  | _ => none

private def readField (s : String) : Option Field := do
  if s == "bool" then return .boolean
  if s == "address" then return .address
  if s == "bytes" then return .tail
  if s.startsWith "uint" then return .uint (← decimal (s.drop 4).toString)
  if s.startsWith "int" then return .sint (← decimal (s.drop 3).toString)
  if s.startsWith "bytes" then return .fixed (← decimal (s.drop 5).toString)
  none

private def readResult (tokens : Tokens) : Option (List Ty × Tokens) := do
  let start ← expect ">" (← expect "-" tokens)
  if let "("::repeated::")"::tail := start then
    guard (repeated.startsWith "uint256*")
    let n ← decimal (repeated.drop 8).toString
    guard (3 ≤ n && n ≤ maxRun)
    return (List.replicate n .number, tail)
  if start.head? == some "(" then parens (atom readKind) start
  else if let "never"::rest := start then return ([], rest)
  else
    let (t, rest) ← atom readKind start
    return ([t], rest)

private def readOperand (s : String) : Option Operand := do
  if let some n := readLocal s then return .var n
  return .const (← decimal s)

private def readFee : Parser Fee
  | "amount"::"("::n::")"::rest => return (.amount (← readOperand n), rest)
  | "memory"::"("::a::","::p::","::n::","::b::")"::rest =>
    return (.memory (← decimal a) (← readOperand p) (← readOperand n) (← decimal b), rest)
  | "reply_range"::"("::base::","::a::","::b::","::n::","::rate::")"::rest =>
    return (.returnRange (← decimal base) (← readOperand a) (← readOperand b) (← readOperand n) (← decimal rate),rest)
  | "account_range"::"("::base::","::a::","::b::","::n::","::rate::")"::rest =>
    return (.accountRange (← decimal base) (← readOperand a) (← readOperand b) (← readOperand n) (← decimal rate),rest)
  | "ranges"::"("::base::","::a::","::b::","::n::","::rate::")"::rest =>
    return (.ranges (← decimal base) (← readOperand a) (← readOperand b) (← readOperand n) (← decimal rate),rest)
  | "exponent"::"("::a::","::n::")"::rest =>
    return (.exponent (← decimal a) (← readOperand n), rest)
  | "branch"::"("::v::","::a::","::b::")"::rest =>
    return (.branch (← readLocal v) (← decimal a) (← decimal b), rest)
  | n::rest => return (.fixed (← decimal n), rest)
  | [] => none

private def readHex (s : String) : Option Octets := do
  guard (s.startsWith "hex\"" && s.endsWith "\"")
  parseHexChars (((s.drop 4).dropEnd 1).toString.toList)

private def readSigned (s : String) : Option Scalar := do
  let z ← match s.toList with
    | '-'::cs => some <| -Int.ofNat (← decimal (String.ofList cs))
    | _ => some <| Int.ofNat (← decimal s)
  guard (-(2^255 : Int) ≤ z && z < (2^255 : Int))
  return .sint (UInt256.ofSignedInt z)

private def hexDigit (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + (c.toNat - 'a'.toNat)) else none

private def hexStep (acc : Nat) (c : Char) : Option Nat :=
  return 16 * acc + (← hexDigit c)

private def readUint (s : String) : Option UInt256 := do
  let n ← match s.toList with
    | '0'::'x'::digits => do
      guard (!digits.isEmpty && digits.length ≤ 64)
      digits.foldlM hexStep 0
    | digits => do
      guard (digits.length ≤ 5)
      let n ← decimal s
      guard (n < 65536)
      pure n
  guard (n < UInt256.size)
  return .ofNat n

private theorem hexDigits_roundtrip (n : Nat) :
    (Nat.toDigits 16 n).foldlM hexStep 0 = some n := by
  have inverse {k : Nat} (hk : k < 16) : hexDigit k.digitChar = some k := by
    have all : ∀ k : Fin 16, hexDigit k.val.digitChar = some k.val := by decide
    exact all ⟨k,hk⟩
  induction n using Nat.base_induction 16 (by decide) with
  | single m hm => simp [Nat.toDigits_of_lt_base hm,hexStep,inverse hm]
  | digit m k hk hm ih =>
    rw [← Nat.toDigits_append_toDigits (by decide) hm hk,Nat.toDigits_of_lt_base hk,
      List.foldlM_append,ih]
    simp [hexStep,inverse hk]

/-- The numeric token parser inverts both branches of the actual printer.
    The whole-document canonical check additionally rules out padding. -/
private theorem uintLiteral_roundtrip (n : UInt256) :
    readUint (literal (.uint n)) = some n := by
  have size : n.toNat < UInt256.size := n.val.isLt
  have back : UInt256.ofNat n.toNat = n := by simp [UInt256.ofNat,UInt256.toNat]
  change readUint (uintLiteral n) = _
  unfold uintLiteral
  split <;> unfold readUint
  · rename_i small
    have short : (Nat.toDigits 10 n.toNat).length ≤ 5 :=
      (Nat.length_toDigits_le_iff (by decide) (by decide)).mpr (by omega)
    have digits : (Nat.toDigits 10 n.toNat).all Char.isDigit := by
      exact List.all_eq_true.mpr fun _ h => Nat.isDigit_of_mem_toDigits (by decide) (by decide) h
    have num : decimal n.toNat.repr = some n.toNat := by
      have val := Nat.ofDigitChars_ten_toDigits (n := n.toNat)
      simp [Nat.ofDigitChars, Nat.mul_comm 10] at val
      simp [decimal,digits,val,guard]
    rw [Nat.toList_repr]
    split
    · rename_i rest bad
      rw [bad] at digits
      contradiction
    · simp [short,num,small,size,back,guard]
  · have fits : (Nat.toDigits 16 n.toNat).length ≤ 64 :=
      (Nat.length_toDigits_le_iff (by decide) (by decide)).mpr size
    simp [fits,hexDigits_roundtrip,size,back,guard]

-- View bounds are decimal metadata, like the operands of @gas.
private def readViewWord (s : String) : Option UInt256 := do
  guard (s.length ≤ 78)
  let n ← decimal s
  guard (n < UInt256.size)
  return .ofNat n

private def readAscii (s : String) : Option Octets := do
  guard (s.startsWith "ascii\"" && s.endsWith "\"" && s.utf8ByteSize ≥ 7)
  let chars := ((s.drop 6).dropEnd 1).toString.toList
  guard (chars.all (fun c => asciiByte c.toNat))
  return chars.map (fun c => UInt8.ofNat c.toNat)

private def readLiteral (s : String) : Option Scalar := do
  if s == "true" then return .boolean true
  if s == "false" then return .boolean false
  if let some bytes := readHex s then return .bytes bytes
  if let some bytes := readAscii s then return .bytes bytes
  return .uint (← readUint s)

private def readGroup (read : Parser Expr) (tokens : Tokens) : Option (Expr × Tokens) := do
  if let ")"::tail := tokens then return (.literal .unit, tail)
  if let names::")"::tail := tokens then
    if let some (start,n) := readRange names then
      return (.tuple ((List.range n).map (fun i => .var (start+i))),tail)
  let (a, rest) ← read tokens
  let op::xs := rest | none
  if op == "," then
    let (args, tail) ← separated read ")" 4095 xs
    guard (!args.isEmpty)
    return (.tuple (a::args), tail)
  let (symbol, tail) :=
    if op == "<" || op == ">" then
      match xs with
      | n::ys => if n == op || n == "=" then (op ++ n, ys) else (op, xs)
      | [] => (op, xs)
    else (op, xs)
  let (b, stop) ← read tail
  let final ← expect ")" stop
  if symbol == "&&" then return (.andThen a b, final)
  if symbol == "||" then return (.orElse a b, final)
  guard (binary.contains symbol)
  return (.apply symbol [] [a,b], final)

private def block (read : Parser Expr) (tokens : Tokens) : Option (Expr × Tokens) := do
  let (body, stop) ← read (← expect "{" tokens)
  return (body, ← expect "}" stop)

private def named (read : Parser Expr) (s : String) (tokens : Tokens) : Option (Expr × Tokens) := do
  if let some value := readLiteral s then return (.literal value, tokens)
  if let some n := readLocal s then
    if let "="::start := tokens then
      let (rhs, final) ← read start
      return (.assign n rhs, final)
    return (.var n, tokens)
  if let some n := readFunc s then
    let (args, tail) ← parens read tokens
    return (.invoke n args, tail)
  -- The grammar and the evaluator use the same primitive vocabulary.
  guard (s == "!" || s.toList.all (fun c => c.isAlphanum || c == '_' || c == '.'))
  let (fields, start) ← match tokens with
    | "<"::rest => separated (atom readField) ">" 4096 rest
    | _ => some ([], tokens)
  guard ((pureTypes s fields).isSome || (fields.isEmpty && (nativeSignature s).isSome))
  let (args, tail) ← parens read start
  return (.apply s fields args, tail)

private def readCharges : Nat → ErrorSyntax.Charges → Parser ErrorSyntax.Charges
  | 0, _, "@gas"::_ => none
  | fuel+1, acc, "@gas"::rest => do
    let (fs,more) ← parens readFee rest
    readCharges fuel (fs::acc) more
  | _, acc, tokens => some (acc.reverse,tokens)

/-- Parse the ordered charges at each role, including the final revert.
    The template supplies the arithmetic and the two uses of the message. -/
private def readFrame (id : Nat) (tokens : Tokens) : Option (Expr × Tokens) := do
  let mut rest := tokens
  let mut groups := []
  let mut copied := false
  for role in ErrorSyntax.roles false do
    let (fs,more) ← readCharges 2048 [] rest
    if role == "@delta" && more.head? == some "@length" then
      copied := true
      continue
    rest ← expect role more
    groups := fs::groups
  let (last,"revert"::op::"("::"buffer"::","::msg::")"::tail) ← readCharges 2048 [] rest | none
  guard (op == ErrorSyntax.name copied)
  let message ← readAscii msg <|> readHex msg
  let f : ErrorSyntax.Frame := ⟨id,copied,message,(last::groups).reverse⟩
  return (← f.expand,tail)

private def atomExpr (read body : Parser Expr) : Parser Expr
  | [] => none
  | "{"::rest => block body ("{"::rest)
  | "("::rest => readGroup read rest
  | "@frame"::"("::name::")"::tail => do readFrame (← readLocal name) tail
  | "abi.cursor"::"("::"buffer"::")"::tail => return (ErrorSyntax.cursor,tail)
  | "@use"::"("::n::")"::tail => return (.var (← readLocal n), tail)
  | "buffer"::"="::rest => do
    let (value,tail) ← read rest
    return (.setBuffer value,tail)
  | "buffer"::rest => some (.buffer,rest)
  | "view_literal"::"("::p::","::n::")"::rest => do
    return (.literal (.view (← readViewWord p) (← readViewWord n)),rest)
  | "tuple"::rest => do
    let (args, tail) ← parens read rest
    return (.tuple args, tail)
  | "int256"::"("::n::")"::rest => return (.literal (← readSigned n), rest)
  | "length"::"("::n::")"::rest => return (.literal (.length (← decimal n)), rest)
  | "reply_literal"::"("::flag::","::data::")"::rest => do
    guard (flag == "true" || flag == "false")
    return (.literal (.reply (flag == "true") (← readHex data)), rest)
  | "if"::rest => do
    let (cond, yesStart) ← read rest
    let (yes, tail) ← block body yesStart
    if let "else"::more := tail then
      let (no, final) ← if more.head? == some "{" then block body more else read more
      return (.branch cond yes no, final)
    return (.branch cond yes (.literal .unit), tail)
  | "unless"::rest => do
    let (cond, start) ← read rest
    let (no, tail) ← block body start
    return (.branch cond (.literal .unit) no, tail)
  | "while"::rest => do
    let (cond, tail) ← read rest
    let (code, final) ← block body tail
    return (.whileDo cond code, final)
  | "loop"::rest => do
    let (types, tail) ← readResult rest
    let (code, final) ← block body tail
    return (.loop types code, final)
  | "for"::index::"in"::"0.."::"<"::rest => do
    let (count, tail) ← read rest
    let (code, final) ← block body tail
    return (.forIn (← readLocal index) count code, final)
  | "build_bytes"::name::"="::rest => do
    let (initial, tail) ← read rest
    let (code, final) ← block body tail
    return (.builder (← readLocal name) initial code, final)
  | "break"::rest => do
    let (value, tail) ← read rest
    return (.exitLoop value, tail)
  | "continue"::rest => some (.nextIter, rest)
  | name::rest => do
    if name == "stop" || name == "invalid" then return (.apply name [] [], rest)
    if name == "return" || name == "revert" then
      let (value, tail) ← read rest
      return (.apply name [] [value], tail)
    named read name rest

/-- Consecutive resource attributes wrap one operand. Preserve each meter
    and its order without consuming one level of control nesting per fee. -/
private def meters (read : Parser Expr) : Nat → List (List Fee) → Parser Expr
  | 0, _, "@gas"::_ => none
  | fuel+1, pending, "@gas"::rest => do
    let (fees, tail) ← parens readFee rest
    meters read fuel (fees::pending) tail
  | _, pending, tokens => do
    let (value, tail) ← read tokens
    return (pending.foldl (fun inner fees => .meter fees inner) value, tail)

private def single (read body : Parser Expr) : Parser Expr :=
  meters (atomExpr read body) 2048 []

/-- Flat lexical bindings and discarded expressions associate to the right.
    Record their left sides and rebuild the AST once at the block boundary.
    A long basic block therefore spends no syntactic nesting fuel on its
    successive statements. -/
private inductive Statement where
  | bind (mutable : Bool) (names : List (Option Nat)) (value : Expr)
  | discard (value : Expr)

private def Statement.wrap (body : Expr) : Statement → Expr
  | .bind writable names value => .bind writable names value body
  | .discard value => .seq value body

private def maxDocumentBytes := 16 * 1024 * 1024
private def maxTokens := 2097152
private def maxNesting := 2048

private def statements (read blockBody : Parser Expr) : Nat → List Statement → Parser Expr
  | 0, _, _ => none
  | fuel+1, pending, "set"::left::"="::right::";"::rest => do
    let (a,n) ← readRange left
    let (b,m) ← readRange right
    guard (m == n && (a+n ≤ b || b+n ≤ a))
    let moves := (List.range n).foldl (fun out i =>
      Statement.discard (.assign (a+i) (.var (b+i))) :: out) pending
    statements read blockBody fuel moves rest
  | fuel+1, pending, head::rest => do
    if head == "let" || head == "mut" || head == "@inline" then
      let (names, tail) ← readBinders rest
      let (value, stop) ← read (← expect "=" tail)
      let start ← expect ";" stop
      return ← statements read blockBody fuel (.bind (head == "mut") names value::pending) start
    let (first, tail) ← single read blockBody (head::rest)
    if let ";"::start := tail then
      return ← statements read blockBody fuel (.discard first::pending) start
    return (pending.foldl Statement.wrap first,tail)
  | _+1, _, [] => none

private def expression : Nat → Bool → Parser Expr
  | 0, _, _ => none
  | fuel+1, allowSeq, tokens =>
    let read := expression fuel false
    let body := expression fuel true
    if allowSeq then statements read body maxTokens [] tokens else single read body tokens

private def readParam : Parser (Nat × Ty)
  | n::":"::ty::rest => return ((← readLocal n, ← readKind ty), rest)
  | _ => none

private def declarations : Nat → Parser (List Func)
  | 0, _ => none
  | fuel+1, "fn"::name::rest => do
    let (params, tail) ← parens readParam rest
    let (ks, start) ← readResult tail
    let (value, stop) ← block (expression maxNesting true) start
    let (more, final) ← declarations fuel stop
    return (⟨← readFunc name, params, ks, value⟩::more, final)
  | _+1, tokens => some ([], tokens)

private def decode (text : String) : Option Document := do
  guard (text.utf8ByteSize ≤ maxDocumentBytes)
  let "evm-lang"::"osaka"::"message"::policy::rest := tokenize text | none
  let entryGas ← EntryGas.parse policy
  guard (rest.length ≤ maxTokens)
  let (code, start) ← match rest with
    | "@code"::"("::s::")"::tail => some (← readHex s, tail)
    | _ => some ([], rest)
  let (fs, tail) ← declarations 1025 start
  let main := match tail with
    | "mut"::"buffer"::"="::"hex\"\""::";"::rest => rest
    | _ => tail
  let (body, []) ← expression maxNesting true main | none
  return ⟨fs, body, code, entryGas⟩

/-- This boundary checks the exact spelling of the entire document.
    Admitting a program for execution additionally requires type checking. -/
def parseRaw (text : String) : Option Document := do
  let d ← decode text
  guard (d.pretty == text)
  return d

/-- Verified fast path for the producer. It already has the original AST
    and a proof of the exact spelling. Reparse every byte and compare the
    entire decoded tree, including all metering and lexical structure. -/
def Document.roundtrips (d : Document) (text : String) (_printed : d.pretty = text) : Bool :=
  decide (decode text = some d)

theorem Document.roundtrips_iff (d : Document) (text : String) (printed : d.pretty = text) :
    d.roundtrips text printed = true ↔ parseRaw text = some d := by
  simp only [roundtrips, decide_eq_true_eq]
  constructor
  · intro h
    simp [parseRaw,h,printed,guard]
  · intro h
    unfold parseRaw at h
    cases hd : decode text with
    | none => simp [hd] at h
    | some a =>
      by_cases ok : a.pretty = text
      · simp [hd,ok,guard] at h
        subst d
        rfl
      · simp [hd,ok,guard] at h
        cases h

theorem canonical {text : String} {d : Document} (h : parseRaw text = some d) :
    d.pretty = text := by
  unfold parseRaw at h
  cases hd : decode text with
  | none => simp [hd] at h
  | some parsed =>
    by_cases equal : parsed.pretty = text
    · simp [hd, guard, equal] at h
      subst d
      exact equal
    · simp [hd, guard, equal] at h
      cases h

theorem reparse {text : String} {d : Document} (h : parseRaw text = some d) :
    parseRaw d.pretty = some d := by rw [canonical h]; exact h

/-- A checked print either fails explicitly (e.g. a syntax budget or
    unsupported spelling), or recovers the same AST, including *all* fees. -/
def Document.printChecked (d : Document) : Option String :=
  if parseRaw d.pretty = some d then some d.pretty else none

theorem Document.printChecked_sound {d : Document} {text : String} (h : d.printChecked = some text) :
    parseRaw text = some d ∧ d.pretty = text := by
  unfold Document.printChecked at h
  split at h
  · rename_i exactParse
    cases h
    exact ⟨exactParse, rfl⟩
  · cases h

theorem Document.printChecked_iff {d : Document} {text : String} :
    d.printChecked = some text ↔ parseRaw text = some d := by
  refine ⟨fun ok => (Document.printChecked_sound ok).1, fun ok => ?_⟩
  simp only [Document.printChecked, canonical ok, ok, ite_true]

/-- Even when several documents have the same reading, a successfully
    exported formal text always identifies one exact document and reading. -/
theorem Document.unique_projection {a b : Document} {text : String}
    (ha : a.printChecked = some text) (hb : b.printChecked = some text) :
    a = b ∧ a.reading = b.reading := by
  have equal := Option.some.inj ((printChecked_sound ha).1.symm.trans (printChecked_sound hb).1)
  exact ⟨equal, congrArg Document.reading equal⟩

end EvmLang.High
