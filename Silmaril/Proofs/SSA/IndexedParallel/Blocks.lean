module

public import Silmaril.SSA.IndexedParallel.Blocks
public import Silmaril.SSA.IndexedParallel.Group
public import Silmaril.SSA.IndexedParallel.Scope
import Silmaril.Proofs.SSA.IndexedParallel.Scope

@[expose] public section

namespace Silmaril.SSA.IndexedParallel

open CategoryTheory Silmaril.Isotope
open Silmaril.Isotope.Institution (InstrSig)
open Silmaril.Isotope.LetParIter.Institution

universe u v w

variable {τ ε : Type u} [TypeFormers τ] {ν : Type w} [DecidableEq ν]
variable {P Q : InstrSig τ ε} {Γ : Ctx ν τ} {n k : Nat} {β : BoundCtx τ n} {A B C : τ}

open LetIter.ProofRelevant.Semantics
variable [Subtyping τ] [TypeModel.{u, v} τ] [Bot ε]

namespace Proofs
variable {l : Nat} {d : Fin l → Nat}

set_option backward.isDefEq.respectTransparency false in
theorem eval_groupBody (M : Model P) (X : Fin k → τ) (p : (Σ i, Fin (d i)) ≃ Fin k)
    (b : Expr P Γ (scope β (fun i => result (block X p i))).2 B)
    (γ : CtxDen Γ) (ρ : BoundDen β) (x : TyDen (result X)) :
    M.eval (groupBody β X p b) γ (frame β X (ρ, x)) =
      M.eval b γ (frame β (fun i => result (block X p i)) (ρ, regroup X p x)) := by
  let Y i := result (block X p i)
  let ξ := slots β X (ρ, fields X x)
  let xs i j := fields X x (p ⟨i, j⟩)
  let ys i := (fields (block X p i)).symm (xs i)
  let row : Branches P Γ (scope β X).2 Y :=
    fun i => serial (block X p i) (fun j => field β X (p ⟨i, j⟩))
  have h (i : Fin l) : M.eval (row i) γ ξ = M.pure (ys i) :=
    eval_serial_pure M _ _ γ ξ (xs i) (fun j => eval_field M X (p ⟨i, j⟩) γ ρ (fields X x))
  change (M.eval (serial Y row) γ ξ >>= fun y =>
    M.eval (rename ((outer β X).up _) (unpack β Y b)) γ (ξ, y)) = _
  rw [eval_serial_pure M Y row γ ξ ys h, Model.pure, pure_bind, eval_rename,
    LetParIter.pullBound_up, pull_outer, eval_unpack]
  rfl

theorem eval_letPar_group (M : Model P) (X : Fin k → τ) (e : Branches P Γ β X)
    (p : (Σ i, Fin (d i)) ≃ Fin k) (b : Expr P Γ (scope β (fun i => result (block X p i))).2 B)
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    M.eval (letPar (fun i => result (block X p i))
      (fun i => gather (block X p i) (fun j => e (p ⟨i, j⟩))) b) γ ρ =
      M.eval (letPar X e (groupBody β X p b)) γ ρ := by
  rw [eval_letPar, eval_letPar, ← eval_gather_group M X e d p, Model.bind, bind_map_left]
  exact congrArg (M.bind (M.eval (gather X e) γ ρ))
    (funext fun x => (eval_groupBody M X p b γ ρ x).symm)

theorem sat_groupBody_iff (M : Model P) (X : Fin k → τ) (p : (Σ i, Fin (d i)) ≃ Fin k)
    (b c : Expr P Γ (scope β (fun i => result (block X p i))).2 B) :
    Sat M ⟨Γ, _, _, B, groupBody β X p b, groupBody β X p c⟩ ↔ Sat M ⟨Γ, _, _, B, b, c⟩ := by
  constructor
  · intro h γ ξ
    obtain ⟨⟨ρ, y⟩, rfl⟩ := (frame β (fun i => result (block X p i))).surjective ξ
    obtain ⟨x, rfl⟩ := (regroup X p).surjective y
    exact (eval_groupBody M X p b γ ρ x).symm.trans ((h γ _).trans (eval_groupBody M X p c γ ρ x))
  · intro h γ ξ
    obtain ⟨⟨ρ, x⟩, rfl⟩ := (frame β X).surjective ξ
    exact (eval_groupBody M X p b γ ρ x).trans ((h γ _).trans (eval_groupBody M X p c γ ρ x).symm)

omit [Subtyping τ] [TypeModel τ] [Bot ε] in
theorem map_groupBody (σ : P ⟶ Q) (X : Fin k → τ) (p : (Σ i, Fin (d i)) ≃ Fin k)
    (b : Expr P Γ (scope β (fun i => result (block X p i))).2 B) :
    (groupBody β X p b).map σ = groupBody β X p (b.map σ) := by
  let Y i := result (block X p i)
  let row (P : InstrSig τ ε) : Branches P Γ (scope β X).2 Y :=
    fun i => serial (block X p i) (fun j => field β X (p ⟨i, j⟩))
  have h : (serial Y (row P)).map σ = serial Y (row Q) := by
    simp only [row, map_serial, map_field]
  let r := (outer β X).up (result Y)
  exact congrArg₂ Expr.let₁ h ((map_rename σ r _).trans (congrArg (rename r) (map_unpack σ Y b)))

end Proofs
end Silmaril.SSA.IndexedParallel
