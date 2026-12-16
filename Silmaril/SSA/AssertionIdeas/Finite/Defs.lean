module

public import Mathlib.Data.Fintype.Prod
public import Silmaril.SSA.AssertionIdeas.Loops.Thms

/-!
# The finite-state variant of Neel Krishnaswami's Target C (§6.7)

A row gives a fault or a finite list of possible successors.
A failed guard is the empty list. Queries are executable weakest
precondition tests. They also compose across nested flowcharts.
-/

@[expose] public section
namespace Silmaril.SSA.AssertionIdeas.Finite

open AssertionPowerset Silmaril.Relational.UB

variable {H X Y : Type}

abbrev Row (H X : Type) := H → Option (List (X × H))

def denote (r : Row H X) : Beh H X := fun h =>
  match r h with
  | none => ⊤
  | some xs => Catastrophic.defined {p | p ∈ xs}

abbrev Query (H X : Type) := (X × H → Bool) → H → Bool

def Computes (f : Query H X) (c : Beh H X) : Prop :=
  ∀ R h, f R h = true ↔ Catastrophic.wp (fun p => R p = true) (c h)

def row (r : Row H X) : Query H X := fun q h =>
  match r h with
  | none => false
  | some xs => xs.all q

def pure (x : X) : Query H X := fun q h => q (x, h)

def bind (f : Query H X) (k : X → Query H Y) : Query H Y :=
  fun q => f (fun z => k z.1 q z.2)

def gate (p : H → Bool) (f : Query H X) : Query H X :=
  fun q h => !p h || f q h

def stages (f : X → Query H (Y ⊕ X)) : Nat → X → Query H Y
  | 0, _ => fun _ _ => true
  | n + 1, x => bind (f x) (Sum.elim pure (stages f n))

/-- One round per possible header configuration suffices, even
when the loop does not terminate. -/
def loop [Fintype H] [Fintype X] (f : X → Query H (Y ⊕ X)) : X → Query H Y :=
  stages f (Fintype.card (X × H))

/-- Compare safety, the specified exits and complements of single
outcomes on the original precondition. -/
def check [Fintype H] [Fintype X] [DecidableEq H] [DecidableEq X]
    (p : H → Bool) (f g : Query H X) (q : X × H → Bool) : Bool :=
  decide (∀ h, p h = true → f q h = true ∧ g q h = true ∧
    ∀ z, f (fun o => decide (o ≠ z)) h = g (fun o => decide (o ≠ z)) h)

/-- Untyped comparison. Where both sides fault there is nothing
else to compare. Where either is safe require both to be safe. -/
def same [Fintype H] [Fintype X] [DecidableEq H] [DecidableEq X]
    (f g : Query H X) : Bool :=
  check (fun h => f (fun _ => true) h || g (fun _ => true) h) f g (fun _ => true)

end Silmaril.SSA.AssertionIdeas.Finite
