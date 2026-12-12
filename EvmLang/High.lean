import EvmLang.Primitives

/-!
The structured message language. Node labels, variable names and function names
live in different namespaces. The index of a child in a syntax tree is stable
across reading projections. Attributes belong to that occurrence, not to all
expressions computing the same value.
-/
namespace EvmLang.High

abbrev Ty := Pure.Kind

/-- Local operands of hidden resource rules are read without invoking a
    function, evaluating another expression or performing a world access. -/
inductive Operand where
  | const (n : Nat)
  | var (name : Nat)
  deriving Repr, DecidableEq

/-- Each fee in the ordered list is an atomic checkpoint. Expansion
    ignores the offset of an empty range. Bounds checks on a returndata
    slice still apply to its start. -/
inductive Fee where
  | fixed (cost : Nat)
  | amount (cost : Operand)
  | memory (base : Nat) (offset size : Operand) (perWord : Nat)
  | returnRange (base : Nat) (dst source size : Operand) (perWord : Nat)
  | accountRange (base : Nat) (owner dst size : Operand) (perWord : Nat)
  | ranges (base : Nat) (first second size : Operand) (perWord : Nat)
  | exponent (base : Nat) (power : Operand)
  | branch (test : Nat) (yes no : Nat)
  deriving Repr, DecidableEq

/-- The body of a binding is its lexical scope. A wildcard still consumes
    its position. The declared result of a loop is the type of its breaks.
    An empty list denotes Never. Unit is a singleton, including for stores. -/
inductive Expr where
  | literal (value : Scalar)
  | var (name : Nat)
  /-- One frame-local mutable bytes binding, initially the empty string.
      Reading copies its value. Assignment replaces it as a whole. -/
  | buffer
  | setBuffer (value : Expr)
  | bind (mutable : Bool) (names : List (Option Nat)) (value body : Expr)
  | assign (name : Nat) (value : Expr)
  | seq (first next : Expr)
  | tuple (items : List Expr)
  | branch (cond yes no : Expr)
  | andThen (left right : Expr)
  | orElse (left right : Expr)
  | loop (result : List Ty) (body : Expr)
  | whileDo (cond body : Expr)
  | forIn (index : Nat) (count body : Expr)
  | exitLoop (value : Expr)
  | nextIter
  | builder (name : Nat) (initial body : Expr)
  | apply (name : String) (fields : List Field) (args : List Expr)
  | invoke (name : Nat) (args : List Expr)
  | meter (fees : List Fee) (body : Expr)
  deriving Repr

-- Explicit nested recursion for kernel-reducible equality of syntax trees.
set_option maxHeartbeats 2000000 in
mutual
def Expr.decEq : (a b : Expr) → Decidable (a = b)
  | .literal a0, b => by
    cases b <;> try exact isFalse (by intro e; contradiction)
    rename_i b0
    exact decidable_of_iff _ (Iff.of_eq (Expr.literal.injEq a0 b0)).symm
  | .var a0, b => by
    cases b <;> try exact isFalse (by intro e; contradiction)
    rename_i b0
    exact decidable_of_iff _ (Iff.of_eq (Expr.var.injEq a0 b0)).symm
  | .buffer, b => by
    cases b <;> try exact isFalse (by intro e; contradiction)
    exact isTrue rfl
  | .setBuffer a, b => by
    cases b <;> try exact isFalse (by intro e; contradiction)
    rename_i v
    letI : Decidable (a = v) := Expr.decEq a v
    exact decidable_of_iff _ (Iff.of_eq (Expr.setBuffer.injEq a v)).symm
  | .bind a0 a1 a2 a3, b => by
    cases b <;> try exact isFalse (by intro e; contradiction)
    rename_i b0 b1 b2 b3
    letI : Decidable (a2 = b2) := Expr.decEq a2 b2
    letI : Decidable (a3 = b3) := Expr.decEq a3 b3
    exact decidable_of_iff _ (Iff.of_eq (Expr.bind.injEq a0 a1 a2 a3 b0 b1 b2 b3)).symm
  | .assign a0 a1, b => by
    cases b <;> try exact isFalse (by intro e; contradiction)
    rename_i b0 b1
    letI : Decidable (a1 = b1) := Expr.decEq a1 b1
    exact decidable_of_iff _ (Iff.of_eq (Expr.assign.injEq a0 a1 b0 b1)).symm
  | .seq a0 a1, b => by
    cases b <;> try exact isFalse (by intro e; contradiction)
    rename_i b0 b1
    letI : Decidable (a0 = b0) := Expr.decEq a0 b0
    letI : Decidable (a1 = b1) := Expr.decEq a1 b1
    exact decidable_of_iff _ (Iff.of_eq (Expr.seq.injEq a0 a1 b0 b1)).symm
  | .tuple a0, b => by
    cases b <;> try exact isFalse (by intro e; contradiction)
    rename_i b0
    letI : Decidable (a0 = b0) := exprsDecEq a0 b0
    exact decidable_of_iff _ (Iff.of_eq (Expr.tuple.injEq a0 b0)).symm
  | .branch a0 a1 a2, b => by
    cases b <;> try exact isFalse (by intro e; contradiction)
    rename_i b0 b1 b2
    letI : Decidable (a0 = b0) := Expr.decEq a0 b0
    letI : Decidable (a1 = b1) := Expr.decEq a1 b1
    letI : Decidable (a2 = b2) := Expr.decEq a2 b2
    exact decidable_of_iff _ (Iff.of_eq (Expr.branch.injEq a0 a1 a2 b0 b1 b2)).symm
  | .andThen a0 a1, b => by
    cases b <;> try exact isFalse (by intro e; contradiction)
    rename_i b0 b1
    letI : Decidable (a0 = b0) := Expr.decEq a0 b0
    letI : Decidable (a1 = b1) := Expr.decEq a1 b1
    exact decidable_of_iff _ (Iff.of_eq (Expr.andThen.injEq a0 a1 b0 b1)).symm
  | .orElse a0 a1, b => by
    cases b <;> try exact isFalse (by intro e; contradiction)
    rename_i b0 b1
    letI : Decidable (a0 = b0) := Expr.decEq a0 b0
    letI : Decidable (a1 = b1) := Expr.decEq a1 b1
    exact decidable_of_iff _ (Iff.of_eq (Expr.orElse.injEq a0 a1 b0 b1)).symm
  | .loop a0 a1, b => by
    cases b <;> try exact isFalse (by intro e; contradiction)
    rename_i b0 b1
    letI : Decidable (a1 = b1) := Expr.decEq a1 b1
    exact decidable_of_iff _ (Iff.of_eq (Expr.loop.injEq a0 a1 b0 b1)).symm
  | .whileDo a0 a1, b => by
    cases b <;> try exact isFalse (by intro e; contradiction)
    rename_i b0 b1
    letI : Decidable (a0 = b0) := Expr.decEq a0 b0
    letI : Decidable (a1 = b1) := Expr.decEq a1 b1
    exact decidable_of_iff _ (Iff.of_eq (Expr.whileDo.injEq a0 a1 b0 b1)).symm
  | .forIn a0 a1 a2, b => by
    cases b <;> try exact isFalse (by intro e; contradiction)
    rename_i b0 b1 b2
    letI : Decidable (a1 = b1) := Expr.decEq a1 b1
    letI : Decidable (a2 = b2) := Expr.decEq a2 b2
    exact decidable_of_iff _ (Iff.of_eq (Expr.forIn.injEq a0 a1 a2 b0 b1 b2)).symm
  | .exitLoop a0, b => by
    cases b <;> try exact isFalse (by intro e; contradiction)
    rename_i b0
    letI : Decidable (a0 = b0) := Expr.decEq a0 b0
    exact decidable_of_iff _ (Iff.of_eq (Expr.exitLoop.injEq a0 b0)).symm
  | .nextIter, b => by
    cases b <;> try exact isFalse (by intro e; contradiction)
    exact isTrue rfl
  | .builder a0 a1 a2, b => by
    cases b <;> try exact isFalse (by intro e; contradiction)
    rename_i b0 b1 b2
    letI : Decidable (a1 = b1) := Expr.decEq a1 b1
    letI : Decidable (a2 = b2) := Expr.decEq a2 b2
    exact decidable_of_iff _ (Iff.of_eq (Expr.builder.injEq a0 a1 a2 b0 b1 b2)).symm
  | .apply a0 a1 a2, b => by
    cases b <;> try exact isFalse (by intro e; contradiction)
    rename_i b0 b1 b2
    letI : Decidable (a2 = b2) := exprsDecEq a2 b2
    exact decidable_of_iff _ (Iff.of_eq (Expr.apply.injEq a0 a1 a2 b0 b1 b2)).symm
  | .invoke a0 a1, b => by
    cases b <;> try exact isFalse (by intro e; contradiction)
    rename_i b0 b1
    letI : Decidable (a1 = b1) := exprsDecEq a1 b1
    exact decidable_of_iff _ (Iff.of_eq (Expr.invoke.injEq a0 a1 b0 b1)).symm
  | .meter a0 a1, b => by
    cases b <;> try exact isFalse (by intro e; contradiction)
    rename_i b0 b1
    letI : Decidable (a1 = b1) := Expr.decEq a1 b1
    exact decidable_of_iff _ (Iff.of_eq (Expr.meter.injEq a0 a1 b0 b1)).symm
termination_by structural a => a

def exprsDecEq : (a b : List Expr) → Decidable (a = b)
  | [], [] => isTrue rfl
  | a::as, b::bs => by
    letI := Expr.decEq a b
    letI := exprsDecEq as bs
    exact decidable_of_iff _ (Iff.of_eq (List.cons.injEq a as b bs)).symm
  | [], _::_ | _::_, [] => isFalse (by intro e; contradiction)
termination_by structural a => a
end

instance : DecidableEq Expr := Expr.decEq

/-- Functions have explicit immutable inputs and an expression result.
    Declarations are checked in order, so recursion cannot bypass purity. -/
structure Func where
  name : Nat
  params : List (Nat × Ty)
  result : List Ty
  body : Expr
  deriving Repr, DecidableEq

/-- Admission policy for a fresh message. Never an in-program branch or
    an extra gas charge. The underlying small-step semantics remains total
    on inputs with arbitrary natural-number gas budgets. -/
inductive EntryGas where
  | evm64 | unrestricted
  deriving Repr, DecidableEq, BEq, Inhabited

def EntryGas.name : EntryGas → String
  | .evm64 => "evm64"
  | .unrestricted => "unrestricted"

def EntryGas.parse : String → Option EntryGas
  | "evm64" => some .evm64
  | "unrestricted" => some .unrestricted
  | _ => none

def EntryGas.limit : EntryGas → Option Nat
  | .evm64 => some (2^64)
  | .unrestricted => none

def EntryGas.admits (p : EntryGas) (gas : Nat) : Bool :=
  p.limit.all (gas < ·)

@[simp] theorem EntryGas.parse_name (p : EntryGas) : parse p.name = some p := by
  cases p <;> rfl

@[simp] theorem EntryGas.evm64_admits (gas : Nat) :
    EntryGas.evm64.admits gas = true ↔ gas < 2^64 := by
  simp [admits, limit]

@[simp] theorem EntryGas.unrestricted_admits (gas : Nat) :
    EntryGas.unrestricted.admits gas = true := rfl

structure Document where
  functions : List Func
  body : Expr
  /-- Explicit code-as-data for evm.codesize and evm.code. Never executed. -/
  code : Octets := []
  entryGas : EntryGas := .evm64
  deriving Repr, DecidableEq

end EvmLang.High
