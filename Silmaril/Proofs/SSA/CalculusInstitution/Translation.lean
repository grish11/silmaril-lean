module

public import Silmaril.SSA.CalculusInstitution.Defs

public section

namespace Silmaril.Proofs.SSA.CalculusInstitution

open CategoryTheory Opposite Silmaril.Logic.Institution Silmaril.SSA.CalculusInstitution

universe u v j t m n d d'

variable {Sign : Type u} [Category.{v} Sign] {L K : Language.{u, j, t} Sign}
  (A : Semantics.{u, v, j, t, m, n, d} L) (B : Semantics.{u, v, j, t, m, n, d'} K)
  {S T : Sign}

theorem natural (β : B.models ⟶ A.models) (f : S ⟶ T) :
    B.reduct f ⋙ (β.app (op S)).toFunctor = (β.app (op T)).toFunctor ⋙ A.reduct f :=
  congrArg Cat.Hom.toFunctor (β.naturality f.op)

theorem sat_translate (F : ∀ X, Equation L X → Equation K X) (β : B.models ⟶ A.models)
    (h : ∀ X M e, B.Holds M (F X e) ↔ A.Holds ((β.app (op X)).toFunctor.obj M) e)
    (M : B.models.obj (op S)) (p : Sentence L S) :
    (B.room S).Sat M (p.translate F) ↔ (A.room S).Sat ((β.app (op S)).toFunctor.obj M) p := by
  change B.Holds ((B.reduct p.link).obj M) (F _ p.equation) ↔ _
  rw [h]
  change A.Holds ((B.reduct p.link ⋙ (β.app (op p.source)).toFunctor).obj M) p.equation ↔ _
  rw [natural A B]
  rfl

theorem unique_extension (P : ∀ S, A.models.obj (op S) → Sentence L S → Prop)
    (hn : ∀ S M e, P S M e.native ↔ A.Holds M e)
    (hm : ∀ (S T : Sign) (f : S ⟶ T) M p, P T M (p.map f) ↔ P S ((A.reduct f).obj M) p)
    (M : A.models.obj (op S)) (p : Sentence L S) : P S M p ↔ (A.room S).Sat M p := by
  calc
    P S M p ↔ P S M (p.equation.native.map p.link) := by rw [Sentence.map_native]
    _ ↔ P _ ((A.reduct p.link).obj M) p.equation.native := hm _ _ _ _ _
    _ ↔ _ := hn _ _ _

theorem expansive (f : S ⟶ T) (r : T ⟶ S) (h : f ≫ r = 𝟙 S) :
    Corridor.ModelExpansive (A.institution.map f) := by
  intro M
  refine ⟨(A.reduct r).obj M, ?_⟩
  change (A.reduct r ⋙ A.reduct f).obj M = M
  rw [← A.reduct_comp, h, A.reduct_id]
  rfl

end Silmaril.Proofs.SSA.CalculusInstitution
