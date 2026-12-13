module

public import Silmaril.Logic.Pomset.Defs
import Silmaril.Proofs.Logic.Pomset.Behaviour

/-! # Consequence and model expansion for pomset behaviours -/

public section

namespace Silmaril.Logic.Pomset

open CategoryTheory Semantics

universe u v w

variable {L : Type v} {K : Type w}

/-- Satisfaction does not depend on the names of occurrences. -/
theorem sat_iso (B : Behaviour.{u} L) {P Q : Pomset.{u} L} (i : Pomset.Iso P Q) :
    institution.Sat L B P ↔ institution.Sat L B Q :=
  ⟨B.property i, B.property i.symm⟩

/-- The satisfaction square also holds between different label universes. -/
theorem sat_relabel (f : L → K) (B : Behaviour.{u} K) (P : Pomset.{u} L) :
    institution.Sat K B (Pomset.relabel f P) ↔ institution.Sat L (reduct f B) P :=
  Iff.rfl

@[simp] theorem reduct_id (A : Behaviour.{u} L) : reduct id A = A := rfl

theorem reduct_comp {J : Type*} (f : L → K) (g : K → J) (B : Behaviour.{u} J) :
    reduct (g ∘ f) B = reduct f (reduct g B) := rfl

/-- The generated language is the least behaviour admitting every given test. -/
theorem generate_le_iff (Γ : Set (Pomset.{u} L)) (B : Behaviour.{u} L) :
    generate Γ ≤ B ↔ Γ ⊆ B.val :=
  Proofs.Logic.Pomset.generate_le_iff Γ B

/-- A positive membership test follows from assumptions precisely when it is
isomorphic to one of them. No closure under prefixes or scheduling is imposed. -/
theorem entails_iff (Γ : Set (Pomset.{u} L)) (Q : Pomset.{u} L) :
    (institution.{u, v}.room L).Entails Γ Q ↔ ∃ P ∈ Γ, Nonempty (Pomset.Iso P Q) :=
  Proofs.Logic.Pomset.entails_iff Γ Q

/-- The isomorphism-closed direct image is left adjoint to reduct under inclusion. -/
theorem image_gc (f : L → K) : GaloisConnection (image.{u} f) (reduct f) :=
  fun A B => (generate_le_iff (Pomset.relabel f '' A.val) B).trans Set.image_subset_iff

/-- Injective maps admit a canonical expansion of every behaviour. -/
theorem reduct_image (f : L → K) (hf : Function.Injective f) (A : Behaviour.{u} L) :
    reduct f (image f A) = A :=
  Proofs.Logic.Pomset.reduct_image f hf A

/-- Every source model expands iff no two labels are identified. -/
theorem modelExpansive_iff {K : Type v} (f : L ⟶ K) :
    (institution.{u, v}.corridor f).ModelExpansive ↔ Function.Injective f :=
  Proofs.Logic.Pomset.surjective_reduct_iff f

/-- The institution's general borrowing law specialises to injective relabellings. -/
theorem entails_relabel_iff {K : Type v} (f : L → K) (hf : Function.Injective f)
    (Γ : Set (Pomset.{u} L)) (P : Pomset.{u} L) :
    (institution.{u, v}.room L).Entails Γ P ↔
      (institution.{u, v}.room K).Entails (Pomset.relabel f '' Γ) (Pomset.relabel f P) :=
  (institution.corridor (↾f)).entails_map_iff ((modelExpansive_iff (↾f)).mpr hf) Γ P

end Silmaril.Logic.Pomset
