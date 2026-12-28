import EvmLang.Check

namespace EvmLang.High

/-- Optional tool policy. A semantic step is never replaced by a cheaper
    surrogate. The interpreter may decline to take it. This preflight
    bounds explicit pure requests and does not purport to sandbox native
    EVM primitives, the allocator or the runtime. -/
def demand (m : Machine) : Nat :=
  match m.control with
  | .args (.prim name fs) rev [] => byteDemand (expandName name) fs rev.reverse
  | .eval (.literal (.bytes bs)) | .eval (.literal (.reply _ bs)) => bs.length
  | _ => 0

def previewFrom (d : Document) (m : Machine) (steps bytes : Nat)
    (rev : List Event := []) : Option Report :=
  if m.done then some ⟨.finished,m,rev.reverse⟩ else
  match steps with
  | 0 => some ⟨.incomplete,m,rev.reverse⟩
  | n+1 =>
    if demand m > bytes then none else
    match d.step m with
    | none => some ⟨.stuck,m,rev.reverse⟩
    | some (next,events) => previewFrom d next n (bytes - demand m) (events.reverse ++ rev)

theorem previewFrom_exact {d : Document} {steps m bytes rev result}
    (ok : previewFrom d m steps bytes rev = some result) :
    runFrom d m steps rev = result := by
  induction steps generalizing m bytes rev with
  | zero =>
    cases h : m.done <;> simpa [previewFrom, runFrom, h] using ok
  | succ n ih =>
    rw [previewFrom] at ok
    rw [runFrom]
    cases h : m.done with
    | true => simpa [h] using ok
    | false =>
      simp only [h, Bool.false_eq_true, ite_false] at ok ⊢
      split at ok
      · contradiction
      · cases step : d.step m with
        | none => simpa [step] using ok
        | some p =>
          rcases p with ⟨next,events⟩
          simp only [step] at ok
          exact ih ok

def Document.preview (d : Document) (i : Input) (steps bytes : Nat) : Option Report :=
  previewFrom d (d.start i) steps bytes

theorem Document.preview_exact {d : Document} {i steps bytes result}
    (ok : d.preview i steps bytes = some result) : d.run i steps = result :=
  previewFrom_exact ok

end EvmLang.High
