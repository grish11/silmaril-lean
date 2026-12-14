module

public import Silmaril.SSA.Isotope.LetIter.Categorical.Kleisli.Thms
public import Silmaril.SSA.Isotope.LetParIter.Categorical.Thms
public import Silmaril.SSA.Isotope.LetParIter.Shared.Defs

/-! # Mixed Kleisli interpretation over an exact type model -/

@[expose] public section

namespace Silmaril.Isotope.LetParIter.Categorical

open CategoryTheory Silmaril.Elgot Isotope.Semantics
open LetIter.Semantics.Categorical (ofTypeModel ofInstructionModel)

universe u v w q

variable {m : Type v → Type v} [Monad m] [LawfulMonad m]
  [Iterate m] [LawfulElgotMonad m] [∀ X Y : Kleisli (ofTypeMonad m), Preorder (X ⟶ Y)]

local notation "K" => Kleisli.Adjunction.toKleisli (ofTypeMonad m)

/-- Evaluate ordered parallel on two constant arrows at the unique input. -/
noncomputable def productOfType (P : FreydCategory.OrderedParallel K) : Parallel.ParOp m :=
  fun x y => (P.par (R := PUnit) (Kleisli.Hom.mk (TypeCat.ofHom fun _ => x))
    (Kleisli.Hom.mk (TypeCat.ofHom fun _ => y))).of PUnit.unit

variable {τ : Type u} [TypeFormers τ] (D : τ → Type v)
  [ProductModel D] [UnitModel D] [CoproductModel D] [EmptyModel D]
  {ν : Type w} [DecidableEq ν] {Φ : Type q} [HasTy Φ τ]
  (M : Isotope.Semantics.InstructionModel D Φ m)

/-- Interpret a mixed derivation in the same exact value and instruction model
as the direct tier interpreter. -/
noncomputable def denoteOfType (P : FreydCategory.OrderedParallel K) {Γ : Ctx ν τ}
    {n : Nat} {β : BoundCtx τ n} {t : Tm ν Φ n} {A : τ} (d : Parallel.Derivation Φ Γ β t A) :=
  letI := ofInstructionModel D M
  denote K P (ofTypeModel D) d

end Silmaril.Isotope.LetParIter.Categorical
