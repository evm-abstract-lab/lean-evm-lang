import EvmLang.Codec
import EvmLang.Machine

namespace EvmLang.High

abbrev Bindings := List (Nat × (Ty × Bool))
abbrev Signatures := List (Nat × (List Ty × List Ty))

structure Context where
  vars : Bindings := []
  funcs : Signatures := []
  effectful : Bool := false
  loopType : Option (List Ty) := none

private def operandType (vars : Bindings) : Operand → Bool
  | .const _ => true
  | .var n => match vars.lookup n with
    | some (.number,_) | some (.length,_) => true
    | _ => false

def Fee.valid (vars : Bindings) : Fee → Bool
  | .fixed _ => true
  | .amount n | .exponent _ n => operandType vars n
  | .memory _ o n _ => operandType vars o && operandType vars n
  | .ranges _ a b n _ | .returnRange _ a b n _ | .accountRange _ a b n _ => operandType vars a && operandType vars b && operandType vars n
  | .branch x _ _ => (vars.lookup x).any (·.1 == .boolean)

private def Context.withVar (c : Context) (n : Nat) (k : Ty) (writable : Bool) : Context :=
  {c with vars := (n,(k,writable)) :: c.vars}

private def Context.bind (c : Context) (names : List (Option Nat)) (types : List Ty)
    (writable : Bool) : Option Context := do
  -- A single binder captures the entire immutable CallResult. Two
  -- binders destructure the same pair without executing the call twice.
  let types := match names,types with
    | [_],[.boolean,.bytes] => [Pure.Kind.reply]
    | _,_ => types
  guard (!names.isEmpty && names.length == types.length && decide (names.filterMap id).Nodup)
  let fresh := (names.zip types).filterMap fun (n,t) => n.map (·,(t,writable))
  return {c with vars := fresh ++ c.vars}

/-- Empty normal result = Never. The unit value is always [.unit].
    A zero-output pure primitive cannot be mistaken for a frame exit. -/
def signature (effectful : Bool) (name : String) (fields : List Field) :
    Option (List Ty × List Ty) := do
  if let some (args,result) := pureTypes name fields then
    guard (!result.isEmpty)
    return (args,result)
  guard (effectful && fields.isEmpty)
  nativeSignature name

theorem pure_signature {name fs a b} (ok : signature false name fs = some (a,b)) :
    pureTypes name fs = some (a,b) ∧ b ≠ [] := by
  cases h : pureTypes name fs with
  | none => simp [signature, h, guard] at ok; cases ok
  | some p =>
    rcases p with ⟨x,y⟩
    cases y with
    | nil => simp [signature, h, guard] at ok; cases ok
    | cons v ys =>
      simp [signature, h, guard] at ok
      obtain ⟨rfl,rfl⟩ := ok
      simp

set_option maxHeartbeats 800000 in
mutual

/-- Type-check all paths, even branches hidden by a constant guard.
    A Never arm contributes no normal result to the join. Effects are
    permitted only in the message body, never in a function declaration. -/
def infer (c : Context) : Expr → Option (List Ty)
  | .literal v => some [Pure.ScalarKind v]
  | .var n => return [(← c.vars.lookup n).1]
  | .buffer => if c.effectful then some [.bytes] else none
  | .setBuffer e => do
    guard c.effectful
    guard ((← infer c e) == [.bytes])
    return [.unit]
  | .bind mutability names value body => do
    let types ← infer c value
    infer (← c.bind names types mutability) body
  | .assign n e => do
    let (ty,true) ← c.vars.lookup n | none
    guard ((← infer c e) == [ty])
    return [.unit]
  | .seq a b => do
    let left ← infer c a
    let right ← infer c b
    return if left.isEmpty then [] else right
  | .tuple items => do
    guard (!items.isEmpty)
    inferArgs c items
  | .branch cond yes no => do
    guard ((← infer c cond) == [.boolean])
    let a ← infer c yes
    let b ← infer c no
    guard (a.isEmpty || b.isEmpty || a == b)
    return if a.isEmpty then b else a
  | .andThen a b | .orElse a b => do
    guard ((← infer c a) == [.boolean])
    let right ← infer c b
    guard (right.isEmpty || right == [.boolean])
    return [.boolean]
  | .loop types body => do
    let _ ← infer {c with loopType := some types} body
    return types
  | .whileDo cond body => do
    let inner := {c with loopType := some [.unit]}
    guard ((← infer inner cond) == [.boolean])
    let _ ← infer inner body
    return [.unit]
  | .forIn n count body => do
    guard ((← infer c count) == [.number])
    let _ ← infer {c.withVar n .number false with loopType := some [.unit]} body
    return [.unit]
  | .exitLoop value => do
    let ks ← c.loopType
    guard (!ks.isEmpty && (← infer c value) == ks)
    return []
  | .nextIter => do
    guard c.loopType.isSome
    return []
  | .builder n initial body => do
    guard ((← infer c initial) == [.bytes])
    let _ ← infer (c.withVar n .bytes true) body
    return [.bytes]
  | .apply name fields args => do
    let (input,output) ← signature c.effectful name fields
    guard ((← inferArgs c args) == input)
    return output
  | .invoke name args => do
    let (input,output) ← c.funcs.lookup name
    guard ((← inferArgs c args) == input)
    return output
  | .meter fs body => do
    guard (fs.all (Fee.valid c.vars))
    infer c body
termination_by structural e => e

private def inferArgs (c : Context) : List Expr → Option (List Ty)
  | [] => some []
  | e::rest => do
    let [t] ← infer c e | none
    return t :: (← inferArgs c rest)
termination_by structural es => es

end

/-- The declaration order is a topological order. A hidden cycle, capture
    of an ambient name or later rebinding of a checked function is rejected. -/
def declarations (sigs : Signatures) : List Func → Option Signatures
  | [] => some sigs
  | f::rest => do
    guard ((sigs.lookup f.name).isNone && !f.result.isEmpty &&
      decide (f.params.map Prod.fst).Nodup)
    let ctx : Context := {vars := f.params.map fun (n,t) => (n,(t,false)), funcs := sigs}
    guard ((← infer ctx f.body) == f.result)
    declarations ((f.name,(f.params.map Prod.snd,f.result))::sigs) rest

/-- Require a proper frame exit on every normal path. Bounds obligations
    and the possibility of silent divergence are checked by the separate
    semantic certificate, never decided by this syntactic test. -/
def Document.valid (d : Document) : Bool :=
  match declarations [] d.functions with
  | none => false
  | some sigs => decide (infer {funcs := sigs, effectful := true} d.body = some [])

def parseWhole (text : String) : Option Document :=
  (parseRaw text).filter Document.valid

theorem parseWhole_iff {text : String} {d : Document} :
    parseWhole text = some d ↔ parseRaw text = some d ∧ d.valid = true := by
  simp [parseWhole]

/-- Publish only the checked spelling. No runtime execution of the program
    is required to print or parse it, including programs with loops. -/
def Document.exportText (d : Document) : Option String :=
  if d.valid then d.printChecked else none

theorem Document.export_iff {d : Document} {text : String} :
    d.exportText = some text ↔ parseWhole text = some d := by
  rw [parseWhole_iff, ← Document.printChecked_iff]
  cases h : d.valid <;> simp [exportText,h]

theorem roundtrip {d : Document} {text : String} (ok : d.exportText = some text) :
    parseWhole text = some d ∧ d.valid = true ∧ d.pretty = text := by
  have parsed := Document.export_iff.mp ok
  obtain ⟨raw,valid⟩ := parseWhole_iff.mp parsed
  exact ⟨parsed,valid,canonical raw⟩

/-- A successful export preserves the entire machine, not just a successful
    result at a selected gas budget. This includes all intermediate steps. -/
theorem exact_replay {d p : Document} {text : String} (ok : d.exportText = some text)
    (parsed : parseWhole text = some p) :
    p.reading = d.reading ∧ p.step = d.step ∧ p.start = d.start ∧ p.run = d.run := by
  cases Option.some.inj (parsed.symm.trans (roundtrip ok).1)
  exact ⟨rfl,rfl,rfl,rfl⟩

end EvmLang.High
