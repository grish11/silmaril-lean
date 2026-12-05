module

public import Silmaril.Logic.Smt.DPLLT.Mixed.Defs
public import Silmaril.Logic.Smt.DPLLT.Arith.Defs
public import Silmaril.Logic.SAT.LRAT.Defs

/-! # An integer lemma closing a Boolean skeleton, checked by LRAT

The typed ground problem over integer constants `x`, `y` and a Boolean constant `flag` is

  `(x < y ∨ flag) ∧ (y < x + 1 ∨ flag) ∧ ¬flag`.

It is stated twice: as `clausal`, three clauses over the atom table `x < y`, `flag`,
`y < x + 1`, and as `problem`, the nonclausal assertion list that `Clausification.skeleton`
clausifies. In both, the plain Boolean erasure is satisfiable, with both comparisons true and
`flag` false.

The lemma `¬(x < y) ∨ ¬(y < x + 1)` needs integrality: `x = 0, y = 1/2` satisfies both
comparisons over the rationals. Its negation becomes the integer rows `x - y ≤ -1` and
`y - x - 1 ≤ -1`, which the weights `[1, 1]` refute. With the lemma appended, the
strengthened CNF has an LRAT refutation.

Constants are named structurally (`name`): the same symbol is the same skeleton atom and the
same arithmetic variable at each use. No solver result is used.
-/

@[expose] public section

namespace Silmaril.Logic.Smt.DPLLT.Mixed.Example

open Uflia (SortCode)

inductive Symbol : (n : Nat) → (Fin n → SortCode Empty) → SortCode Empty → Type where
  | x : Symbol 0 Fin.elim0 .int
  | y : Symbol 0 Fin.elim0 .int
  | flag : Symbol 0 Fin.elim0 .bool

def Symbol.code {n inputs output} : Symbol n inputs output → Nat
  | .x => 0
  | .y => 1
  | .flag => 2

def signature : Uflia.Signature Empty := ⟨Symbol⟩

abbrev Formula := Uflia.Formula signature

/-- Constants are named by their symbol; every other term is unnamed. -/
def name {s : SortCode Empty} (p : Uflia.Term signature s) : Option Nat :=
  match p with
  | .app (.uf symbol) _ => some (Symbol.code (show Symbol _ _ _ from symbol))
  | _ => none

/-- Both terms are named, by the same name. -/
def sameName {s : SortCode Empty} (p q : Uflia.Term signature s) : Bool :=
  match name p, name q with
  | some i, some j => i == j
  | _, _ => false

def x : Uflia.Term signature .int := .app (.uf Symbol.x) (fun i => i.elim0)
def y : Uflia.Term signature .int := .app (.uf Symbol.y) (fun i => i.elim0)
def flag : Formula := .app (.uf Symbol.flag) (fun i => i.elim0)

def mkNot (p : Formula) : Formula := .app .not (fun _ => p)
def mkOr (p q : Formula) : Formula := .app .or (Fin.cases p (fun _ => q))

/-- `x < y`. -/
def below : Formula := .app .lt (Fin.cases x fun _ => y)

/-- `y < x + 1`. -/
def within : Formula :=
  .app .lt (Fin.cases y fun _ => .app .add (Fin.cases x fun _ => Uflia.Term.integer 1))

/-- The nonclausal assertion list. -/
def problem : Uflia.Problem signature := [mkOr below flag, mkOr within flag, mkNot flag]

/-- The atom table `x < y`, `flag`, `y < x + 1`. -/
def atoms : AtomMap signature := ⟨#[below, flag, within]⟩

def belowAtom : atoms.Index := ⟨0, by decide⟩
def flagAtom : atoms.Index := ⟨1, by decide⟩
def withinAtom : atoms.Index := ⟨2, by decide⟩

/-- `x < y ∨ flag`, `y < x + 1 ∨ flag`, `¬flag`. -/
def clauses : Problem atoms :=
  [[⟨belowAtom, true⟩, ⟨flagAtom, true⟩], [⟨withinAtom, true⟩, ⟨flagAtom, true⟩], [⟨flagAtom, false⟩]]

/-- `¬(x < y) ∨ ¬(y < x + 1)`. -/
def integral : Clause atoms := [⟨belowAtom, false⟩, ⟨withinAtom, false⟩]

/-- The clauses strengthened by the integer lemma. -/
def clausal : Mixed.Clausal signature := ⟨atoms, clauses, [integral]⟩

/-- The plain erasure, with no proposed lemmas. -/
def erased : Mixed.Clausal signature := ⟨atoms, clauses, []⟩

/-- Farkas weights for the rows of the lemma's negation. -/
def weights : Arith.Certificate := .farkas [1, 1]

/-- One RUP step deriving the empty clause from `¬flag`, the two clauses and the lemma. -/
def refutation : List SAT.LRAT.Step := [.add 5 [] [3, 1, 2, 4]]

end Silmaril.Logic.Smt.DPLLT.Mixed.Example
