module

public import Silmaril.Logic.Temporal.TLA.Smt.Integer.Leaf.Defs

/-! # Structured proofs of an integer TLA+ theorem, as scoped `BY ONLY` leaves

A TLA+ proof may assert intermediate steps before its `QED`. `Tree` is such a proof over a
theorem `Statement`: a `BY ONLY` leaf, or a labelled assertion step `<level>label. F`, its
own proof and the rest of the block. `Tree.leaves` lists the leaves the proof consists of,
each as a typed `Leaf.ByOnly` over the facts in its scope:

* a leaf of the step's proof proves `F` from the statement's context and the steps of
  enclosing blocks before it. The step itself is not in that scope;
* a leaf of the rest of the block proves the current goal from that context and the step,
  as a fact with origin `.step level label`, which only a citation `<level>label` makes
  usable (`LeafScope.Origin.retention`). The facts of the step's proof (its own steps) are
  not in that scope.

The rule is a cut: the step's formula becomes a fact only for the leaves after the step,
and its proof is a list of leaves that must also be proved. `Tree.valid_of_leaves` (`Thms`)
proves the theorem's judgment from the validity of every leaf; certifying a later leaf that
cites a step does not establish the step. Each leaf keeps the selection, typing and
certificate binding of `Leaf`, so a `Leaf.Certificate` binds evidence to exactly that leaf's
usable facts and goal.

An unnamed `SUFFICES F` (TLA+2 §7.4.4) is the other cut, with the roles of the two parts
exchanged:

* a leaf of its justification proves the current goal from the statement's context and `F`,
  as a fact with origin `.sufficient`, which no citation names and `ONLY` drops (as in the
  front end's `ProofFrontEnd.resolveProof`); `F` is not a fact anywhere else;
* a leaf of the rest of the block proves `F` from the context before the step.

`Tree.valid_of_leaves` requires the leaves of both parts, so `F` is never assumed: the rest
of the block must establish it (`Statement.valid_of_suffices`).

What a tree cannot express: named `SUFFICES`, `SUFFICES ASSUME … PROVE`, `CASE`, `HAVE`,
`TAKE`, `WITNESS`, `PICK`, plain `BY`, `DEF` and theorem citations. A step does not declare
constants, so every leaf has the statement's valuation.
-/

@[expose] public section

namespace Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps

open Resolution DataElab DataElab.Tagged
open LeafScope (Citation)
open Leaf (Fact Statement ByOnly)

universe u

/-- A proof of a statement's goal from its context. -/
inductive Tree where
  /-- `BY ONLY citations`. -/
  | leaf (citations : List Citation)
  /-- `<level>label. formula` with its proof `proof`, then the rest of the block. -/
  | step (level : Nat) (label : String) (formula : Term) (proof rest : Tree)
  /-- An unnamed `SUFFICES formula` with its proof `justification`, then the rest of the
  block, which proves `formula`. -/
  | suffices (formula : Term) (justification rest : Tree)
  deriving Repr

/-- The statement a step's proof proves: the same context, with the step's formula as goal. -/
def asserting (s : Statement) (formula : Term) : Statement :=
  ⟨s.name, s.facts, formula⟩

/-- The statement after a step: the step's formula is a further fact, with a step origin. -/
def after (s : Statement) (level : Nat) (label : String) (formula : Term) :
    Statement :=
  ⟨s.name, s.facts ++ [⟨.step level label, formula⟩], s.goal⟩

/-- The statement a `SUFFICES` step's justification proves: the same goal, with the step's
formula as a further fact, with the `SUFFICES` origin. -/
def assuming (s : Statement) (formula : Term) : Statement :=
  ⟨s.name, s.facts ++ [⟨.sufficient, formula⟩], s.goal⟩

/-- The leaves of a proof of `s`, in source order, each over the facts in its scope. -/
def Tree.leaves : Statement → Tree → List ByOnly
  | s, .leaf citations => [⟨s, citations⟩]
  | s, .step level label formula proof rest =>
    proof.leaves (asserting s formula) ++ rest.leaves (after s level label formula)
  | s, .suffices formula justification rest =>
    justification.leaves (assuming s formula) ++ rest.leaves (asserting s formula)

/-- A theorem with a structured proof. -/
structure Proof where
  statement : Statement
  tree : Tree
  deriving Repr

def Proof.leaves (p : Proof) : List ByOnly := p.tree.leaves p.statement

/-- The proof's judgment: that of the theorem. -/
def Proof.Valid (p : Proof) (policy : Policy.{u}) : Prop := p.statement.obligation.Valid policy

end Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps
