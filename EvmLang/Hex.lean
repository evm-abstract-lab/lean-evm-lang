import Std

namespace EvmLang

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

end EvmLang
