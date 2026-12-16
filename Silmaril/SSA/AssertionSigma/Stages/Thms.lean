module

public import Silmaril.SSA.AssertionSigma.Stages.Defs
import Silmaril.Proofs.SSA.AssertionSigma.Stages

/-! # Partial representation over a general presheaf dominance -/

public section

namespace Silmaril.SSA.AssertionSigma.Dominance

open CategoryTheory Opposite

universe u

variable {C : Type u} [SmallCategory C] {D : Dominance C} {A B : PSh C}

theorem coherent_stageMay (p : D.Map A B) : D.Coherent (stageMay p) :=
  Proofs.coherent_stageMay p

theorem stageMay_injective : Function.Injective (stageMay (D := D) (A := A) (B := B)) :=
  Proofs.stageMay_injective

/-- The four local tests characterize Kleisli arrows for any dominance.
The stage transformers uniquely determine the arrow. -/
theorem stage_representation (F : Stages A B) :
    D.Coherent F ↔ ∃! p : D.Map A B, stageMay p = F :=
  Proofs.stage_representation F

/-- Exact extension criterion for global Σ-observations. Distinct coherent
extensions can agree on the open tests. -/
theorem kleisli_iff_extension (t : Answer (D.tests B) → Answer (D.tests A)) :
    (∃ g : A ⟶ D.liftObj B, ∀ q, (t q).val = may (outcomes (D.decode g)) q.val) ↔
      ∃ F : Stages A B, D.Coherent F ∧ Extends F t :=
  Proofs.kleisli_iff_extension t

end Silmaril.SSA.AssertionSigma.Dominance
