import EvmLang.Syntax
import Std.Data.String.ToNat

namespace EvmLang

private def split (sep : Char) (s : String) := (s.toList.splitOn sep).map String.ofList
private def join (sep : Char) (xs : List String) := String.intercalate (String.singleton sep) xs

private theorem split_join (sep : Char) {xs : List String} (ne : xs ≠ [])
    (clean : ∀ s ∈ xs, sep ∉ s.toList) : split sep (join sep xs) = xs := by
  simp only [split,join,String.toList_intercalate,String.toList_singleton]
  rw [List.splitOn_intercalate sep (by simpa using clean) (by simpa)]
  simp [List.map_map,Function.comp_def]

private def hexHi (b : UInt8) := (b.toNat / 16).digitChar
private def hexLo (b : UInt8) := (b.toNat % 16).digitChar
private def nibble (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat-48)
  else if 'a' ≤ c && c ≤ 'f' then some (10+c.toNat-97) else none

private def hexPair (a b : Char) : Option UInt8 := do
  return UInt8.ofNat (16 * (← nibble a) + (← nibble b))

set_option maxRecDepth 2048 in
private theorem pair_inverse : ∀ b : UInt8, hexPair (hexHi b) (hexLo b) = some b := by
  have checked : ∀ i : Fin 256, let b := UInt8.ofNat i.val; hexPair (hexHi b) (hexLo b) = some b := by decide
  intro b
  simpa using checked ⟨b.toNat,b.toNat_lt⟩

def hexChars : List UInt8 → List Char
  | [] => []
  | b::bs => hexHi b :: hexLo b :: hexChars bs

def parseHexChars : List Char → Option (List UInt8)
  | [] => some []
  | a::b::cs => return (← hexPair a b) :: (← parseHexChars cs)
  | [_] => none

@[simp] theorem parse_hexChars (bs : List UInt8) : parseHexChars (hexChars bs) = some bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [hexChars,parseHexChars,pair_inverse,ih]

def hex (bs : List UInt8) := String.ofList ('0'::'x'::hexChars bs)
def unhex (s : String) : Option (List UInt8) :=
  match s.toList with | '0'::'x'::cs => parseHexChars cs | _ => none

@[simp] theorem unhex_hex (bs : List UInt8) : unhex (hex bs) = some bs := by simp [unhex,hex]

def Bytes.words : Bytes → List String
  | .literal bs => [hex bs]
  | .padded bs p n => ["pad_slice",hex bs,p.repr,n.repr]

private def parseBytes : List String → Option Bytes
  | [s] => return .literal (← unhex s)
  | ["pad_slice",s,p,n] => return .padded (← unhex s) (← p.toNat?) (← n.toNat?)
  | _ => none

@[simp] private theorem parse_bytes (b : Bytes) : parseBytes b.words = some b := by
  cases b <;> simp [Bytes.words,parseBytes,Nat.toNat?_repr]

def Program.rows : Program → List (List String)
  | .charge c next => ["charge",c.repr] :: next.rows
  | .finish c .stop => [["stop","gas",c.repr]]
  | .finish c (.returned b) => [["return","gas",c.repr] ++ b.words]
  | .finish c (.reverted b) => [["revert","gas",c.repr] ++ b.words]

def header := "evm-lang/1 osaka message"
def Program.lines (p : Program) := header :: p.rows.map (join ' ')
def pretty (p : Program) := join '\n' p.lines

private def parseRows : List (List String) → Option Program
  | ["charge",c]::rest => return .charge (← c.toNat?) (← parseRows rest)
  | [["stop","gas",c]] => return .finish (← c.toNat?) .stop
  | [("return"::"gas"::c::bs)] => return .finish (← c.toNat?) (.returned (← parseBytes bs))
  | [("revert"::"gas"::c::bs)] => return .finish (← c.toNat?) (.reverted (← parseBytes bs))
  | _ => none

private theorem parse_rows (p : Program) : parseRows p.rows = some p := by
  induction p with
  | charge c p ih => simp [Program.rows,parseRows,Nat.toNat?_repr,ih]
  | finish c e => cases e <;> simp [Program.rows,parseRows,Nat.toNat?_repr]

private abbrev Clean (s : String) := ' ' ∉ s.toList ∧ '\n' ∉ s.toList

private theorem nat_clean (n : Nat) : Clean n.repr := by
  constructor <;> intro h <;> rw [Nat.toList_repr] at h <;>
    have bad := Nat.isDigit_of_mem_toDigits (by decide : 0 < 10) (by decide : 10 ≤ 10) h <;> contradiction

set_option maxRecDepth 2048 in
private theorem clean_pair : ∀ b : UInt8,
    hexHi b ≠ ' ' ∧ hexLo b ≠ ' ' ∧ hexHi b ≠ '\n' ∧ hexLo b ≠ '\n' := by
  have checked : ∀ i : Fin 256, let b := UInt8.ofNat i.val
    hexHi b ≠ ' ' ∧ hexLo b ≠ ' ' ∧ hexHi b ≠ '\n' ∧ hexLo b ≠ '\n' := by decide
  intro b
  simpa using checked ⟨b.toNat,b.toNat_lt⟩

private theorem hex_clean (bs : List UInt8) : Clean (hex bs) := by
  have h : ' ' ∉ hexChars bs ∧ '\n' ∉ hexChars bs := by
    induction bs with
    | nil => simp [hexChars]
    | cons b bs ih =>
      obtain ⟨a,c,d,e⟩ := clean_pair b
      simp_all [hexChars,ne_comm]
  simpa [Clean,hex] using h

private theorem bytes_clean (b : Bytes) : ∀ s ∈ b.words, Clean s := by
  cases b with
  | literal bs => simpa [Bytes.words] using hex_clean bs
  | padded bs p n =>
    simp [Bytes.words]
    exact ⟨by decide,hex_clean bs,nat_clean p,nat_clean n⟩

private theorem row_shape (p : Program) : ∀ row ∈ p.rows, row ≠ [] ∧ ∀ s ∈ row, Clean s := by
  induction p with
  | charge c p ih =>
    simp only [Program.rows,List.mem_cons,forall_eq_or_imp]
    exact ⟨⟨by simp,by simp; exact ⟨by decide,nat_clean c⟩⟩,ih⟩
  | finish c e =>
    cases e with
    | stop => simp [Program.rows]; exact ⟨by decide,by decide,nat_clean c⟩
    | returned b | reverted b =>
      simp [Program.rows]
      exact ⟨by decide,by decide,nat_clean c,bytes_clean b⟩

private theorem line_clean {row : List String} (h : ∀ s ∈ row, Clean s) : '\n' ∉ (join ' ' row).toList := by
  induction row with
  | nil => decide
  | cons a r ih =>
    cases r with
    | nil => simpa [join] using (h a (by simp)).2
    | cons b bs =>
      have hr := ih (fun s hs => h s (by simp [hs]))
      simpa [join,String.intercalate_cons_cons,List.mem_append] using And.intro (h a (by simp)).2 hr

/-- Parse and type-check the complete file. Byte operands and natural gas
    costs are distinct AST fields. Only canonical spellings are accepted. -/
def parseWhole (text : String) : Option Program := do
  let h::lines := split '\n' text | none
  guard (h == header)
  let p ← parseRows (lines.map (split ' '))
  guard (pretty p == text)
  return p

@[simp] theorem parse_pretty (p : Program) : parseWhole (pretty p) = some p := by
  have lines : split '\n' (pretty p) = p.lines := by
    apply split_join _ (by simp [Program.lines])
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · decide
    · obtain ⟨row,mem,rfl⟩ := List.mem_map.mp hs
      exact line_clean (row_shape p row mem).2
  have rows : (p.rows.map (join ' ')).map (split ' ') = p.rows := by
    rw [List.map_map]
    calc
      _ = p.rows.map id := by
        apply List.map_congr_left
        intro row mem
        exact split_join _ (row_shape p row mem).1 (fun s hs => ((row_shape p row mem).2 s hs).1)
      _ = _ := List.map_id _
  simp [parseWhole,lines,Program.lines,rows,parse_rows,guard]

theorem pretty_of_parse {text : String} {p : Program} (h : parseWhole text = some p) : pretty p = text := by
  unfold parseWhole at h
  split at h <;> simp_all [guard,Option.bind_eq_some_iff]

end EvmLang
