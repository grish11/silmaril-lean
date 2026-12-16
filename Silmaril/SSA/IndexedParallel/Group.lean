module

public import Silmaril.SSA.IndexedParallel.Coherence

import Silmaril.Proofs.SSA.IndexedParallel.Group

/-! # Evaluation of regrouped and permuted native forks -/

@[expose] public section

namespace Silmaril.SSA.IndexedParallel

open CategoryTheory Silmaril.Isotope
open Silmaril.Isotope.Institution (InstrSig)
open Silmaril.Isotope.LetParIter.Institution
open IndexedProducts (Profile Spelling)

universe u v w

variable {τ ε : Type u} [TypeFormers τ] {ν : Type w} [DecidableEq ν]
variable {P Q : InstrSig τ ε} {Γ : Ctx ν τ} {n k : Nat} {β : BoundCtx τ n} {A B C : τ}

open LetIter.ProofRelevant.Semantics
variable [Subtyping τ] [TypeModel.{u, v} τ] [Bot ε]

variable {l : Nat}

theorem eval_gather_reindex (M : Model P) (X : Fin k → τ) (e : Branches P Γ β X)
    (p : Fin l ≃ Fin k) (γ : CtxDen Γ) (ρ : BoundDen β) :
    permute X p <$> M.eval (gather X e) γ ρ =
      M.eval (gather (X ∘ p) (fun i => e (p i))) γ ρ :=
  Proofs.eval_gather_reindex M X e p γ ρ

theorem eval_gather_group (M : Model P) (X : Fin k → τ) (e : Branches P Γ β X)
    (d : Fin l → Nat) (p : (Σ i, Fin (d i)) ≃ Fin k) (γ : CtxDen Γ) (ρ : BoundDen β) :
    regroup X p <$> M.eval (gather X e) γ ρ =
      M.eval (gather (fun i => result (block X p i))
        (fun i => gather (block X p i) (fun j => e (p ⟨i, j⟩)))) γ ρ :=
  Proofs.eval_gather_group M X e d p γ ρ

end Silmaril.SSA.IndexedParallel
