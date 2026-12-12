import EvmLang.High

/-!
Lossless abbreviations for constructing Error(string). These templates
expand to ordinary applications, lexical bindings and ordered meters.
The two variants preserve reloaded start and length, wrapped offsets and
dirty padding. Recognition checks the entire expanded expression.
-/
namespace EvmLang.High.ErrorSyntax

abbrev Charges := List (List Fee)

structure Frame where
  start : Nat
  copied : Bool
  message : Octets
  fees : List Charges

def name (copied : Bool) : String :=
  if copied then "abi.error_copy" else "abi.error_words"

def roles (copied : Bool) : List String :=
  ["@base","@arg","@size","@data","@reload"] ++ (if copied then [] else ["@delta"]) ++ ["@length"]

private def num (n : Nat) : Expr := .literal (.uint (.ofNat n))
private def add (a b : Expr) := Expr.apply "+" [] [a,b]
private def sub (a b : Expr) := Expr.apply "-" [] [a,b]
private def uint (e : Expr) := Expr.apply "unpack_bytes" [.uint 256] [e]

def cursor : Expr := uint (.apply "slice_zero_padded" [] [.buffer,num 64,num 32])

private def bindings (n : Nat) (values : List Expr) (fees : List Charges) (exit : Expr) :
    Option Expr :=
  match values,fees with
  | [], [last] => some (last.foldr Expr.meter exit)
  | a::as,first::rest => do
    return .bind false [some n] (first.foldr Expr.meter a) (← bindings (n+1) as rest exit)
  | _,_ => none

/-- The header and data starts are independent word computations. The
    argument of revert uses the actual cursor sampled after the writes. -/
def Frame.expand (f : Frame) : Option Expr :=
  let x := fun i => Expr.var (f.start+i)
  let window := fun p n => Expr.apply ((name f.copied) ++ "_window") []
    [.buffer,x 0,.literal (.bytes f.message),p,n]
  let reload := uint (window (num 64) (num 32))
  let size := (f.message.length+31)/32*32
  let (values,len) := if f.copied then
      ([cursor,add (num 4) (x 0),add (num 32) (x 1),add (num 32) (x 2),reload,
        sub (add (num size) (x 3)) (x 4)],5)
    else
      ([cursor,add (x 0) (num 4),add (x 0) (num 36),add (x 0) (num 68),reload,
        sub (x 0) (x 4),add (num (68+size)) (x 5)],6)
  bindings f.start values f.fees (.apply "revert" [] [window (x 4) (x len)])

private def unmeter : Expr → Charges × Expr
  | .meter fees e => let (fs,v) := unmeter e; (fees::fs,v)
  | e => ([],e)

private def collect (start : Nat) (fees : List Charges) : Nat → Expr → Option Frame
  | 0, _ => none
  | fuel+1, .bind false [_] value body =>
    collect start ((unmeter value).1::fees) fuel body
  | _+1, exit => do
    let (final,.apply "revert" [] [.apply op [] [_,_,.literal (.bytes message),_,_]]) := unmeter exit | none
    let copied := op == "abi.error_copy_window"
    guard (copied || op == "abi.error_words_window")
    return ⟨start,copied,message,(final::fees).reverse⟩

/-- Every accepted abbreviation has exactly the original AST as its
    elaboration. Equality includes fee operands, temporary names and all
    discarded-looking arithmetic, even in exceptional executions. -/
def recognize (e : Expr) : Option {f : Frame // f.expand = some e} := do
  let .bind false [some id] value _ := e | none
  let (_,v) := unmeter value
  let .apply "unpack_bytes" _ _ := v | none
  guard (v == cursor)
  let f ← collect id [] 8 e
  if h : f.expand = some e then return ⟨f,h⟩
  else none

end EvmLang.High.ErrorSyntax
