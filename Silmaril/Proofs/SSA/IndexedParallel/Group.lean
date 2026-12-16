module

public import Silmaril.SSA.IndexedParallel.Coherence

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

namespace Proofs
variable {l : Nat}

private theorem eval_gather_pack (M : Model P) (X : Fin k → τ) (e : Branches P Γ β X)
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    M.eval (gather X e) γ ρ =
      (fields X).symm <$> fork M.pairing (fun i => TyDen (X i)) (fun i => M.eval (e i) γ ρ) := by
  rw [← eval_gather, Functor.map_map]
  simp only [Equiv.symm_apply_apply]
  exact (id_map _).symm

theorem eval_gather_reindex (M : Model P) (X : Fin k → τ) (e : Branches P Γ β X)
    (p : Fin l ≃ Fin k) (γ : CtxDen Γ) (ρ : BoundDen β) :
    permute X p <$> M.eval (gather X e) γ ρ =
      M.eval (gather (X ∘ p) (fun i => e (p i))) γ ρ := by
  let Y i := TyDen (X i)
  let a i := M.eval (e i) γ ρ
  rw [eval_gather_pack M (X ∘ p)]
  change _ = (fields (X ∘ p)).symm <$> fork M.pairing (Y ∘ p) (fun i => a (p i))
  rw [← fork_reindex, ← eval_gather M X e, Functor.map_map, Functor.map_map]
  rfl

theorem eval_gather_group (M : Model P) (X : Fin k → τ) (e : Branches P Γ β X)
    (d : Fin l → Nat) (p : (Σ i, Fin (d i)) ≃ Fin k) (γ : CtxDen Γ) (ρ : BoundDen β) :
    regroup X p <$> M.eval (gather X e) γ ρ =
      M.eval (gather (fun i => result (block X p i))
        (fun i => gather (block X p i) (fun j => e (p ⟨i, j⟩)))) γ ρ := by
  let Y i := TyDen (X i)
  let a i := M.eval (e i) γ ρ
  let R i := result (block X p i)
  let pack i := (fields (block X p i)).symm
  let inner i := fork M.pairing (fun j => Y (p ⟨i,j⟩)) (fun j => a (p ⟨i,j⟩))
  rw [eval_gather_pack M R]
  have h (i : Fin l) : M.eval (gather (block X p i) (fun j => e (p ⟨i,j⟩))) γ ρ = pack i <$> inner i :=
    eval_gather_pack M _ _ _ _
  simp only [h]
  rw [← fork_natural M.pairing (fun i => Values (block X p i)) (fun i => TyDen (R i))
    (fun i => pack i) inner, ← fork_group M.pairing Y d p a, ← eval_gather M X e]
  simp only [Functor.map_map]
  rfl

end Proofs
end Silmaril.SSA.IndexedParallel
