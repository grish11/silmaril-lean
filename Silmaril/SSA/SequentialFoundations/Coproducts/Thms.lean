module

public import Silmaril.SSA.SequentialFoundations.Coproducts.Defs
import Silmaril.Proofs.SSA.SequentialFoundations.Coproducts

/-! # Distributive Freyd structure from Neel Krishnaswami's chosen sums -/

@[expose] public section

namespace SSA.SequentialFoundations

open CategoryTheory MonoidalCategory Limits

universe u v w
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  (F : Freyd.{w} V)

/-- Preservation is independent of the globally selected coproducts. -/
theorem preservesSums : PreservesFiniteCoproducts (includePure F) :=
  Proofs.preservesSums F

theorem valueDistributive [HasFiniteCoproducts V] : DistributiveTensor V :=
  Proofs.valueDistributive (V := V)

theorem action_preserves_pair (Γ : V) (A B : Computation F) :
    PreservesColimit (pair A B) (leftAction F Γ) :=
  Proofs.action_preserves_pair F Γ A B

theorem sumIso_inl (A B : V) :
    (includePure F).map (Distributive.inl A B) ≫ (sumIso F A B).hom = coprod.inl :=
  (computationColimit F A B).comp_coconePointUniqueUpToIso_hom (colimit.isColimit _) ⟨.left⟩

theorem sumIso_inr (A B : V) :
    (includePure F).map (Distributive.inr A B) ≫ (sumIso F A B).hom = coprod.inr :=
  (computationColimit F A B).comp_coconePointUniqueUpToIso_hom (colimit.isColimit _) ⟨.right⟩

variable [SymmetricCategory V]

instance : DistributivePremonoidalCategory (Computation F) where
  left_isIso Γ A B := by
    have := action_preserves_pair F Γ.val A B
    change IsIso (coprodComparison (leftAction F Γ.val) A B)
    infer_instance

instance : FreydCategory.CentralUnit (includePure F) :=
  ⟨PremonoidalCategory.isCentral_id _⟩

/-- For any choices on V. One may locally install valueSums and valueDistributive. -/
instance [HasFiniteCoproducts V] [DistributiveTensor V] :
    DistributiveFreydCategory (includePure F) where
  toFreydCategory := inferInstance
  preservesFiniteCoproducts := preservesSums F

end SSA.SequentialFoundations
