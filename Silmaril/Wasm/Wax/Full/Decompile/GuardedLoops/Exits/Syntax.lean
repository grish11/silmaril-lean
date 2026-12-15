module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

open Fragment.ParseProfile

def opening (v : Token) : List Token := [.quote, v, .colon, .do_, .lbrace] ++ header

/-- The token grammar allows the parser's label identifiers and keywords, including shadowing. -/
inductive Lines : List String → Tree → List Token → Prop where
  | step {ns} : Lines ns .step []
  | exit {ns i v x} : Parse.identOrKeyword? v = some x → Visible x ns i →
      Lines ns (.exit i) [.brIf, .quote, v, .ident "k", .semi]
  | before {ns i v x p ts} : Parse.identOrKeyword? v = some x → Visible x ns i →
      p ≠ .step → Lines ns p ts → Lines ns (.before i p) (.brIf :: .quote :: v :: .ident "k" :: .semi :: ts)
  | op {ns p ts} (a) : Lines ns p ts → Lines ns (.op a p) (Slots.kinds a ++ ts)
  | nest {ns q p is ts v x} : Parse.identOrKeyword? v = some x →
      Lines (x :: ns) q is → Lines ns p ts →
      Lines ns (.nest q p) (opening v ++ is ++ .rbrace :: .rbrace :: ts)
  | bare {ns q p is ts} : Lines ns q is → Lines ns p ts →
      Lines ns (.bare q p) (header ++ is ++ .rbrace :: ts)

def Script (p : Tree) (ts : List Token) (w : Root := .wrapped) : Prop :=
  match w with
  | .wrapped => ∃ v x body, Parse.identOrKeyword? v = some x ∧ Lines [x] p body ∧
      ts = Source.beginKinds.take 12 ++ opening v ++ body ++ Source.closeKinds
  | .bare => ∃ body, Lines [] p body ∧
      ts = Source.beginKinds.take 12 ++ header ++ body ++ Source.closeKinds.drop 1

/-- Canonical names depend only on source-block depth. Disjoint sibling scopes may reuse names. -/
def canonicalName (d : Nat) := String.ofList ('X' :: List.replicate d 'X')

def openWords (d : Nat) : List PTok :=
  [.word "'", .ident (canonicalName d), .word ":", .word "do", .word "{"] ++ intro

def branchWords (d i : Nat) : List PTok :=
  [.word "br_if", .word "'", .ident (canonicalName (d - 1 - i)), .ident "k", .word ";"]

def armWords (d : Nat) : Tree → List PTok
  | .step => []
  | .exit i => branchWords d i
  | .before i p => branchWords d i ++ armWords d p
  | .op a p => Slots.words a ++ armWords d p
  | .nest q p => openWords d ++ armWords (d + 1) q ++ .word "}" :: .word "}" :: armWords d p
  | .bare q p => intro ++ armWords d q ++ .word "}" :: armWords d p

abbrev bodyWords (d : Nat) := armWords (d + 1)

def program (p : Tree) (w : Root := .wrapped) : List PTok :=
  match w with
  | .wrapped => Source.head.take 12 ++ openWords 0 ++ bodyWords 0 p ++ Source.closeWords
  | .bare => Source.head.take 12 ++ intro ++ armWords 0 p ++ Source.closeWords.drop 1

def render (p : Tree) (w : Root := .wrapped) : String := spell (program p w)

end Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
