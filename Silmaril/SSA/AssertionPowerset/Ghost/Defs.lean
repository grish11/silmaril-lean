module

public import Silmaril.SSA.AssertionPowerset.Instructions.Thms

/-! # The optional ghost operations of Krishnaswami's §§5.3 and 8

These are behaviours. They do not change the syntax of λ_lab.
-/

@[expose] public section

namespace Silmaril.SSA.AssertionPowerset.Ghost

open SSA.SepAlg Silmaril.Relational.UB

universe u
variable {H X : Type u}

/-- A failed test diverges. -/
noncomputable def guard (P : Set H) (c : Beh H X) : Beh H X :=
  fun h => @ite _ (h ∈ P) (Classical.propDecidable _) (c h) ⊥

def choose (X : Type u) : Beh H X :=
  fun h => Catastrophic.defined {p | p.2 = h}

variable [SSA.SepAlg H]

noncomputable def assumePart (P : Set H) : Beh H PUnit :=
  guard (star P Set.univ) (ret PUnit.unit)

def possible (P : Set H) : Set H := (wand Set.univ (star P Set.univ)ᶜ)ᶜ

/-- Nondeterministically add a compatible heap satisfying the assertion. -/
def inhale (P : Set H) : Beh H PUnit :=
  fun h => Catastrophic.defined {p | ∃ a ∈ P, Join a h p.2}

/-- A relational loop simulation can guess a target and keep only matching states. -/
noncomputable def relate {Y : Type u} (R : X → Y → Set H) (x : X) : Beh H Y :=
  seq (choose Y) (fun y => guard (R x y) (ret y))

end Silmaril.SSA.AssertionPowerset.Ghost
