module

public import Silmaril.SSA.IndexedParallel.Coherence
public import Silmaril.SSA.IndexedParallel.Renaming
import Silmaril.Proofs.SSA.IndexedParallel.Scope

/-! # Slot access, scope permutation and both continuation conversions -/

@[expose] public section

namespace Silmaril.SSA.IndexedParallel

open CategoryTheory Silmaril.Isotope
open Silmaril.Isotope.Institution (InstrSig)
open Silmaril.Isotope.LetParIter.Institution

universe u v w

variable {τ ε : Type u} [TypeFormers τ] {ν : Type w} [DecidableEq ν]
variable {P Q : InstrSig τ ε} {Γ : Ctx ν τ} {n k : Nat} {β : BoundCtx τ n} {A B C : τ}

theorem map_serial (σ : P ⟶ Q) (X : Fin k → τ) (e : Branches P Γ β X) :
    (serial X e).map σ = serial X (fun i => (e i).map σ) :=
  Proofs.map_serial σ X e

theorem map_field (σ : P ⟶ Q) (X : Fin k → τ) (i : Fin k) :
    (field (Γ := Γ) β X i).map σ = field β X i :=
  Proofs.map_field σ X i

theorem map_pack (σ : P ⟶ Q) (X : Fin k → τ) (b : Expr P Γ (.snoc β (result X)) B) :
    (pack β X b).map σ = pack β X (b.map σ) :=
  Proofs.map_pack σ X b

theorem pack_congr [Subtyping τ] (z : ε) (X : Fin k → τ) (b c : Expr P Γ (.snoc β (result X)) B)
    (h : Related z b c) : Related z (pack β X b) (pack β X c) :=
  .let₁ (.refl _) (.rename _ h)

open LetIter.ProofRelevant.Semantics
open LetParIter (pullBound)
variable [Subtyping τ] [TypeModel.{u, v} τ] {l : Nat}

theorem pull_outer (X : Fin k → τ) (ρ : BoundDen β) (xs : Values X) :
    pullBound (outer β X) (slots β X (ρ, xs)) = ρ :=
  Proofs.pull_outer X ρ xs

theorem pull_align (X : Fin k → τ) (p : Fin l ≃ Fin k) (ρ : BoundDen β) (xs : Values X) :
    pullBound (align β X p) (slots β X (ρ, xs)) =
      slots β (X ∘ p) (ρ, fun i => xs (p i)) :=
  Proofs.pull_align X p ρ xs

variable [Bot ε]

theorem eval_field (M : Model P) (X : Fin k → τ) (i : Fin k)
    (γ : CtxDen Γ) (ρ : BoundDen β) (xs : Values X) :
    M.eval (field β X i) γ (slots β X (ρ, xs)) = M.pure (xs i) :=
  Proofs.eval_field M X i γ ρ xs

theorem eval_letPar_reindex (M : Model P) (X : Fin k → τ) (e : Branches P Γ β X)
    (p : Fin l ≃ Fin k) (b : Expr P Γ (scope β (X ∘ p)).2 B) (γ : CtxDen Γ) (ρ : BoundDen β) :
    M.eval (letPar (X ∘ p) (fun i => e (p i)) b) γ ρ =
      M.eval (letPar X e (rename (align β X p) b)) γ ρ :=
  Proofs.eval_letPar_reindex M X e p b γ ρ

theorem eval_pack (M : Model P) (X : Fin k → τ) (b : Expr P Γ (.snoc β (result X)) B)
    (γ : CtxDen Γ) (ρ : BoundDen β) (xs : Values X) :
    M.eval (pack β X b) γ (slots β X (ρ, xs)) = M.eval b γ (ρ, (fields X).symm xs) :=
  Proofs.eval_pack M X b γ ρ xs

theorem sat_unpack_pack (M : Model P) (X : Fin k → τ) (b : Expr P Γ (.snoc β (result X)) B) :
    Sat M ⟨Γ, _, _, B, unpack β X (pack β X b), b⟩ :=
  Proofs.sat_unpack_pack M X b

theorem sat_pack_unpack (M : Model P) (X : Fin k → τ) (b : Expr P Γ (scope β X).2 B) :
    Sat M ⟨Γ, _, _, B, pack β X (unpack β X b), b⟩ :=
  Proofs.sat_pack_unpack M X b

theorem eval_letPar_pack (M : Model P) (X : Fin k → τ) (e : Branches P Γ β X)
    (b : Expr P Γ (.snoc β (result X)) B) (γ : CtxDen Γ) (ρ : BoundDen β) :
    M.eval (letPar X e (pack β X b)) γ ρ = M.eval ((gather X e).let₁ b) γ ρ :=
  Proofs.eval_letPar_pack M X e b γ ρ

end Silmaril.SSA.IndexedParallel
