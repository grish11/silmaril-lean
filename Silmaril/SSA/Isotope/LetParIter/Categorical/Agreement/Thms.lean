module

public import Silmaril.SSA.Isotope.LetParIter.Categorical.Agreement.Defs
import Silmaril.Proofs.SSA.Isotope.LetParIter.Categorical.Agreement

/-! # From ordered Kleisli parallel to coherent monadic pairing -/

@[expose] public section

namespace Silmaril.Isotope.LetParIter.Categorical

open CategoryTheory Silmaril.Elgot Isotope.Semantics
open LetIter.Semantics.Categorical (ofTypeModel ctxObj boundObj freeEnv boundEnv)

universe u v w q

variable {m : Type v → Type v} [Monad m] [LawfulMonad m]
  [∀ X Y : Kleisli (ofTypeMonad m), Preorder (X ⟶ Y)]

local notation "K" => Kleisli.Adjunction.toKleisli (ofTypeMonad m)

/-- Pure reindexing along a point determines the shared-input operation everywhere. -/
theorem par_at (P : FreydCategory.OrderedParallel K) {R A B : Type v}
    (f : (K).obj R ⟶ (K).obj A) (g : (K).obj R ⟶ (K).obj B) (r : R) :
    (P.par f g).of r = productOfType P (f.of r) (g.of r) :=
  Proofs.par_at P f g r

/-- Restriction to constant arrows inherits the symmetric product laws.
No iteration or mixed soundness diagrams are needed to construct this pairing. -/
noncomputable def pairingOfType (P : FreydCategory.OrderedParallel K) : ParallelPairing m where
  pair := productOfType P
  natural := by exact (Proofs.pairing P).natural
  swap := by exact (Proofs.pairing P).swap
  assoc := by exact (Proofs.pairing P).assoc
  rightUnit := by exact (Proofs.pairing P).rightUnit

variable [Iterate m] [LawfulElgotMonad m]
  {τ : Type u} [TypeFormers τ] (D : τ → Type v)
  [ProductModel D] [UnitModel D] [CoproductModel D] [EmptyModel D]
  {ν : Type w} [DecidableEq ν] {Φ : Type q} [HasTy Φ τ]
  (M : Isotope.Semantics.InstructionModel D Φ m)

/-- At every packed environment the independent mixed Kleisli interpretation
agrees with the common monadic evaluator using the induced product. Another
product can be substituted if it agrees on constant inputs. This compares
fixed derivations and requires no typing-coherence or primitive-purity premise. -/
theorem denoteOfType_eq (P : FreydCategory.OrderedParallel K)
    {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {t : Tm ν Φ n} {A : τ}
    (d : Parallel.Derivation Φ Γ β t A)
    (γ : ctxObj (ofTypeModel D) Γ) (ρ : boundObj (ofTypeModel D) β) :
    (denoteOfType D M P d).of (γ, ρ) =
      d.denote D M (pairingOfType P).pair (iterControl D m) (freeEnv D γ) (boundEnv D ρ) :=
  Proofs.denoteOfType_eq D M P d γ ρ

end Silmaril.Isotope.LetParIter.Categorical
