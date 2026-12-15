module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

open Fragment.ParseProfile

def opening (v : Token) : List Token := [.quote, v, .colon, .do_, .lbrace] ++ header

/-- The token grammar allows the parser's label identifiers and keywords, including shadowing. -/
inductive Lines : List String → Tree → List Token → Prop where
  | exit {ns i v x} : Parse.identOrKeyword? v = some x → Visible x ns i →
      Lines ns (.exit i) [.brIf, .quote, v, .ident "k", .semi]
  | op {ns p ts} (a) : Lines ns p ts → Lines ns (.op a p) (Slots.kinds a ++ ts)
  | nest {ns q p is ts v x} : Parse.identOrKeyword? v = some x →
      Lines (x :: ns) q is → Lines ns p ts →
      Lines ns (.nest q p) (opening v ++ is ++ .rbrace :: .rbrace :: ts)
  | bare {ns q p is ts} : Lines ns q is → Lines ns p ts →
      Lines ns (.bare q p) (header ++ is ++ .rbrace :: ts)

def Script (p : Tree) (ts : List Token) : Prop :=
  ∃ v x body, Parse.identOrKeyword? v = some x ∧ Lines [x] p body ∧
    ts = Source.beginKinds.take 12 ++ opening v ++ body ++ Source.closeKinds

/-- Canonical names depend only on source-block depth. Disjoint sibling scopes may reuse names. -/
def canonicalName (d : Nat) := String.ofList ('X' :: List.replicate d 'X')

def openWords (d : Nat) : List PTok :=
  [.word "'", .ident (canonicalName d), .word ":", .word "do", .word "{"] ++ intro

def bodyWords (d : Nat) : Tree → List PTok
  | .exit i => [.word "br_if", .word "'", .ident (canonicalName (d - i)), .ident "k", .word ";"]
  | .op a p => Slots.words a ++ bodyWords d p
  | .nest q p => openWords (d + 1) ++ bodyWords (d + 1) q ++ .word "}" :: .word "}" :: bodyWords d p
  | .bare q p => intro ++ bodyWords d q ++ .word "}" :: bodyWords d p

def program (p : Tree) : List PTok := Source.head.take 12 ++ openWords 0 ++ bodyWords 0 p ++ Source.closeWords
def render (p : Tree) : String := spell (program p)

end Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
