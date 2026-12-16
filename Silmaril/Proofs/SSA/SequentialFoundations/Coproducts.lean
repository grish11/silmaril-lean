module

public import Silmaril.SSA.SequentialFoundations.Coproducts.Defs

/-! # Distributive Freyd structure from Neel Krishnaswami's chosen sums -/

@[expose] public section

namespace SSA.SequentialFoundations.Proofs

open CategoryTheory MonoidalCategory Limits

universe u v w
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  (F : Freyd.{w} V)

/-- Preservation is independent of the globally selected coproducts. -/
theorem preservesSums : PreservesFiniteCoproducts (includePure F) := by
  have := valueSums (V := V)
  have : ∀ A B : V, PreservesColimit (pair A B) (includePure F) := fun A B =>
    preservesColimit_of_preserves_colimit_cocone (valueColimit A B)
      ((isColimitMapCoconeBinaryCofanEquiv _ _ _).symm (computationColimit F A B))
  have : PreservesColimitsOfShape (Discrete WalkingPair) (includePure F) :=
    ⟨fun {K} => preservesColimit_of_iso_diagram _ (diagramIsoPair K).symm⟩
  have : PreservesColimit (Functor.empty.{0} V) (includePure F) :=
    preservesColimit_of_preserves_colimit_cocone valueInitial
      ((isColimitMapCoconeEmptyCoconeEquiv _ _).symm (computationInitial F))
  have := preservesColimitsOfShape_pempty_of_preservesInitial (includePure F)
  exact ⟨fun n => PreservesFiniteCoproducts.of_preserves_binary_and_initial _ (Fin n)⟩

private def contextColimit (Γ A B : V) :
    IsColimit (BinaryCofan.mk (Γ ◁ Distributive.inl A B) (Γ ◁ Distributive.inr A B)) :=
  BinaryCofan.IsColimit.mk _ Distributive.case Distributive.inl_case Distributive.inr_case
    (fun f g _ hl hr => Distributive.case_ext
      (hl.trans (Distributive.inl_case f g).symm) (hr.trans (Distributive.inr_case f g).symm))

theorem valueDistributive [HasFiniteCoproducts V] : DistributiveTensor V := by
  constructor
  intro Γ A B
  have : PreservesColimit (pair A B) (tensorLeft Γ) :=
    preservesColimit_of_preserves_colimit_cocone (valueColimit A B)
      ((isColimitMapCoconeBinaryCofanEquiv _ _ _).symm (contextColimit Γ A B))
  change IsIso (coprodComparison (tensorLeft Γ) A B)
  infer_instance

theorem action_preserves_pair (Γ : V) (A B : Computation F) :
    PreservesColimit (pair A B) (leftAction F Γ) := by
  have := preservesSums F
  have h := isColimitOfPreserves (includePure F) (contextColimit Γ A.val B.val)
  have k := (isColimitMapCoconeBinaryCofanEquiv _ _ _) h
  refine preservesColimit_of_preserves_colimit_cocone (computationColimit F A.val B.val)
    ((isColimitMapCoconeBinaryCofanEquiv _ _ _).symm ?_)
  have he {X Y : V} (f : X ⟶ Y) :
      (leftAction F Γ).map ((includePure F).map f) = (includePure F).map (Γ ◁ f) := F.act_J Γ f
  rw [he, he]
  exact k

end SSA.SequentialFoundations.Proofs
