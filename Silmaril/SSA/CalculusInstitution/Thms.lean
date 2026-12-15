module

public import Silmaril.SSA.CalculusInstitution.Defs
import Silmaril.Proofs.SSA.CalculusInstitution.Translation

/-! # Translation and borrowing for equations with explicit signature maps -/

@[expose] public section

namespace Silmaril.SSA.CalculusInstitution.Semantics

open CategoryTheory Opposite Silmaril.Logic.Institution

universe u v j t m n d d'

variable {Sign : Type u} [Category.{v} Sign] {L K : Language.{u, j, t} Sign}
  (A : Semantics.{u, v, j, t, m, n, d} L) (B : Semantics.{u, v, j, t, m, n, d'} K)
  {S T : Sign}

/-- Satisfaction on native equations and the institution law uniquely determine
satisfaction on all sentences, including equations imported along noninjective maps. -/
theorem unique_extension (P : ∀ S, A.models.obj (op S) → Sentence L S → Prop)
    (hn : ∀ S M e, P S M e.native ↔ A.Holds M e)
    (hm : ∀ (S T : Sign) (f : S ⟶ T) M p, P T M (p.map f) ↔ P S ((A.reduct f).obj M) p)
    (M : A.models.obj (op S)) (p : Sentence L S) : P S M p ↔ (A.room S).Sat M p :=
  Silmaril.Proofs.SSA.CalculusInstitution.unique_extension A P hn hm M p

/-- A retraction supplies an expansion of every model. -/
theorem expansive (f : S ⟶ T) (r : T ⟶ S) (h : f ≫ r = 𝟙 S) :
    Corridor.ModelExpansive (A.institution.map f) :=
  Silmaril.Proofs.SSA.CalculusInstitution.expansive A f r h

theorem entails_iff (f : S ⟶ T) (r : T ⟶ S) (h : f ≫ r = 𝟙 S)
    (Γ : Set (Sentence L S)) (p : Sentence L S) :
    (A.room S).Entails Γ p ↔ (A.room T).Entails (Sentence.map f '' Γ) (p.map f) :=
  Corridor.entails_map_iff (A.institution.map f) (A.expansive f r h) Γ p

theorem natural (β : B.models ⟶ A.models) (f : S ⟶ T) :
    B.reduct f ⋙ (β.app (op S)).toFunctor = (β.app (op T)).toFunctor ⋙ A.reduct f :=
  Silmaril.Proofs.SSA.CalculusInstitution.natural A B β f

theorem sat_translate (F : ∀ X, Equation L X → Equation K X) (β : B.models ⟶ A.models)
    (h : ∀ X M e, B.Holds M (F X e) ↔ A.Holds ((β.app (op X)).toFunctor.obj M) e)
    (M : B.models.obj (op S)) (p : Sentence L S) :
    (B.room S).Sat M (p.translate F) ↔ (A.room S).Sat ((β.app (op S)).toFunctor.obj M) p :=
  Silmaril.Proofs.SSA.CalculusInstitution.sat_translate A B F β h M p

/-- Lift a native equation translation and a natural model translation.
Only the local equality test needs to be compared. -/
def comorphism (F : ∀ X, Equation L X → Equation K X) (β : B.models ⟶ A.models)
    (h : ∀ X M e, B.Holds M (F X e) ↔ A.Holds ((β.app (op X)).toFunctor.obj M) e) :
    Inst.CoHom A.inst B.inst where
  Φ := 𝟭 Sign
  ρ :=
    { app := fun S => ⟨Sentence.translate F, (β.app (op S)).toFunctor,
        sat_translate A B F β h⟩
      naturality := fun _ _ f =>
        Room.hom_ext rfl (natural A B β f).symm }

end Silmaril.SSA.CalculusInstitution.Semantics
