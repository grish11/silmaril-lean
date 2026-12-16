module

public import Silmaril.SSA.IndexedParallel.Lower.Institution
public import Silmaril.SSA.IndexedProducts.Effects

/-! # Value and scope equivalences for the native lower-tier models -/

@[expose] public section

namespace Silmaril.SSA.IndexedParallel.Lower

open Silmaril.Isotope Semantics
open Parallel (Tier CaseTypes Control ParOp)

universe u v

variable {τ : Type u} {k n l : Nat} (D : τ → Type v)

/-- Pull back a target environment along a typed renaming. -/
def pull {β : BoundCtx τ n} {δ : BoundCtx τ l} (r : BoundCtx.Renaming β δ)
    (ρ : BoundEnv D δ) : BoundEnv D β := fun i => r.typed i ▸ ρ (r.toFun i)

abbrev Values (X : Fin k → τ) := IndexedProducts.Tuple (fun i => D (X i))

/-- Native slots count down from the newest binder. -/
def snocEnv (β : BoundCtx τ n) (A : τ) : BoundEnv D β × D A ≃ BoundEnv D (.snoc β A) :=
  (Equiv.prodComm _ _).trans (Fin.consEquiv (fun i => D ((β.snoc A).get i)))

/-- Append the fields in order, with an inverse recovering both the ambient
environment and all fields. -/
def slots : {n k : Nat} → (β : BoundCtx τ n) → (X : Fin k → τ) →
    BoundEnv D β × Values D X ≃ BoundEnv D (scope β X).2
  | _, 0, β, X => Equiv.prodUnique (BoundEnv D β) (Values D X)
  | _, _+1, β, X => ((Equiv.refl _).prodCongr (Fin.consEquiv (fun i => D (X i))).symm).trans
      ((Equiv.prodAssoc _ _ _).symm.trans
        (((snocEnv D β (X 0)).prodCongr (Equiv.refl _)).trans (slots (.snoc β (X 0)) (Fin.tail X))))

theorem slots_step (β : BoundCtx τ n) (X : Fin (k + 1) → τ) (ρ : BoundEnv D β) (xs : Values D X) :
    slots D β X (ρ, xs) = slots D (.snoc β (X 0)) (Fin.tail X) (ρ.snoc (xs 0), Fin.tail xs) := rfl

section Products

variable [HasProduct τ] [HasUnit τ] [ProductModel D] [UnitModel D]

/-- Decode the packed product using the model's product and unit isomorphisms. -/
def fields : {k : Nat} → (X : Fin k → τ) → D (result X) ≃ Values D X
  | 0, X => UnitModel.unitEquiv.trans (Equiv.equivPUnit (Values D X)).symm
  | 1, X => (Equiv.piUnique (fun i => D (X i))).symm
  | _+2, X => (ProductModel.productEquiv (X 0) (result (Fin.tail X))).trans
      (((Equiv.refl _).prodCongr (fields (Fin.tail X))).trans (Fin.consEquiv (fun i => D (X i))))

def frame (β : BoundCtx τ n) (X : Fin k → τ) :
    BoundEnv D β × D (result X) ≃ BoundEnv D (scope β X).2 :=
  ((Equiv.refl _).prodCongr (fields D X)).trans (slots D β X)

theorem frame_step (β : BoundCtx τ n) (X : Fin (k + 2) → τ) (ρ : BoundEnv D β) (a : D (result X)) :
    frame D β X (ρ, a) =
      let b := ProductModel.productEquiv (D := D) (X 0) (result (Fin.tail X)) a
      frame D (.snoc β (X 0)) (Fin.tail X) (ρ.snoc b.1, b.2) := rfl

/-- Each call of the arbitrary operation sees the native *packed* tail.
Moving a product isomorphism through an operation would require a naturality law. -/
def fork {m : Type v → Type v} [Monad m] (F : ParOp m) :
    {k : Nat} → (X : Fin k → τ) → ((i : Fin k) → m (D (X i))) → m (D (result X))
  | 0, _, _ => pure (UnitModel.unitEquiv.symm PUnit.unit)
  | 1, _, a => a 0
  | _+2, X, a => F (a 0) (fork F (Fin.tail X) (Fin.tail a)) >>=
      fun v => pure ((ProductModel.productEquiv (D := D) (X 0) (result (Fin.tail X))).symm v)

end Products

variable {D} {t : Tier} [CaseTypes t τ]

/-- Retain the variant index even if some payload types are equal. -/
def variants (C : Control t D Id) (h : t.HasCase) :
    {k : Nat} → (X : Fin k → τ) → D (choice h X) ≃ IndexedProducts.Variant (fun i => D (X i))
  | 0, _ => (C.zero h).trans (Equiv.equivOfIsEmpty _ _)
  | 1, X => (Equiv.uniqueSigma (fun i => D (X i))).symm
  | _+2, X => (C.sum h (X 0) (choice h (Fin.tail X))).trans
      (((Equiv.refl _).sumCongr (variants C h (Fin.tail X))).trans
        (IndexedProducts.splitVariant (fun i => D (X i))).symm)

end Silmaril.SSA.IndexedParallel.Lower
