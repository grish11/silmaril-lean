module

public import Silmaril.SSA.IndexedParallel.Lower.Values
import Silmaril.Proofs.SSA.IndexedParallel.Lower.Interpret

@[expose] public section

namespace Silmaril.SSA.IndexedParallel.Lower

open CategoryTheory Silmaril.Isotope
open Silmaril.Isotope.Institution (InstrSig)
open Parallel (Tier CaseTypes Tm Derivation)
open IndexedProducts (Profile Spelling)

universe u v w

variable {τ ε : Type u} [HasProduct τ] [HasUnit τ] {ν : Type w} [DecidableEq ν]
variable {t : Tier} [CaseTypes t τ] {P Q : InstrSig τ ε} {Γ : Ctx ν τ}
  {n k : Nat} {β : BoundCtx τ n} {A B C : τ}

open Semantics
open Parallel (Control)
open Parallel.Institution (Model)

variable {D : τ → Type v} [ProductModel D] [UnitModel D] (ht : t ≠ .iter) (L : Control t D Id)

namespace Proofs

set_option backward.isDefEq.respectTransparency false in
theorem eval_serial_bind (M : Model D P) (X : Fin k → τ) (e : Branches t P Γ β X)
    (γ : FreeEnv D Γ) (ρ : BoundEnv D β) {R : Type v} (cont : D (result X) → M.M R) :
    (Expr.eval ht L M (serial X e) γ ρ >>= cont) =
      (IndexedProducts.sequence (fun i => Expr.eval ht L M (e i) γ ρ) >>= fun xs => cont ((fields D X).symm xs)) := by
  induction k using Nat.twoStepInduction with
  | zero =>
    change (pure (UnitModel.unitEquiv.symm PUnit.unit) >>= cont) = _
    rw [IndexedProducts.sequence, pure_bind, pure_bind]
    rfl
  | one =>
    simp only [IndexedProducts.sequence, bind_assoc, pure_bind]
    rfl
  | more k _ ih =>
    let join := (ProductModel.productEquiv (D := D) (X 0) (result (Fin.tail X))).symm
    change ((Expr.eval ht L M (e 0) γ ρ >>= fun a => Expr.eval ht L M (serial (Fin.tail X) (Fin.tail e)) γ ρ >>=
      fun b => pure (join (a, b))) >>= cont) = _
    rw [IndexedProducts.sequence]
    simp only [bind_assoc, pure_bind]
    apply congrArg (Expr.eval ht L M (e 0) γ ρ >>= ·)
    funext a
    exact ih (Fin.tail X) (Fin.tail e) (fun b => cont (join (a, b)))

theorem eval_serial (M : Model D P) (X : Fin k → τ) (e : Branches t P Γ β X)
    (γ : FreeEnv D Γ) (ρ : BoundEnv D β) :
    Expr.eval ht L M (serial X e) γ ρ =
      (fields D X).symm <$> IndexedProducts.sequence (fun i => Expr.eval ht L M (e i) γ ρ) := by
  simpa only [bind_pure, bind_pure_comp] using eval_serial_bind ht L M X e γ ρ pure

set_option backward.isDefEq.respectTransparency false in
theorem eval_letTuple (M : Model D P) (X : Fin k → τ) (e : Expr t P Γ β (result X))
    (b : Expr t P Γ (scope β X).2 B) (γ : FreeEnv D Γ) (ρ : BoundEnv D β) :
    Expr.eval ht L M (letTuple X e b) γ ρ =
      (Expr.eval ht L M e γ ρ >>= fun a => Expr.eval ht L M b γ (frame D β X (ρ, a))) := by
  match k with
  | 0 => exact congrArg (Expr.eval ht L M e γ ρ >>= ·) (funext (eval_unpack ht L M X b γ ρ))
  | 1 => rfl
  | _+2 =>
    apply congrArg (Expr.eval ht L M e γ ρ >>= ·)
    funext a
    let v := ProductModel.productEquiv (D := D) (X 0) (result (Fin.tail X)) a
    exact eval_unpack ht L M (Fin.tail X) b γ (ρ.snoc v.1) v.2

set_option backward.isDefEq.respectTransparency false in
theorem eval_letPar (M : Model D P) (X : Fin k → τ) (e : Branches t P Γ β X)
    (b : Expr t P Γ (scope β X).2 B) (γ : FreeEnv D Γ) (ρ : BoundEnv D β) :
    (letPar X e b).eval ht L M γ ρ =
      (fork D M.par X (fun i => (e i).eval ht L M γ ρ) >>= fun v => b.eval ht L M γ (frame D β X (ρ, v))) := by
  rw [← eval_gather]
  match k with
  | 0 => exact (pure_bind (m := M.M) ((UnitModel.unitEquiv (D := D)).symm PUnit.unit)
      (fun _ => b.eval ht L M γ ρ)).symm
  | 1 => rfl
  | _+2 => exact eval_letTuple ht L M X (gather X e) b γ ρ

variable (hc : t.HasCase)

set_option backward.isDefEq.respectTransparency false in
theorem eval_tag (M : Model D P) (X : Fin k → τ) (i : Fin k) (a : Expr t P Γ β (X i))
    (γ : FreeEnv D Γ) (ρ : BoundEnv D β) :
    Expr.eval ht L M (tag hc X i a) γ ρ =
      (Expr.eval ht L M a γ ρ >>= fun v => pure ((variants L hc X).symm ⟨i, v⟩)) := by
  induction k using Nat.twoStepInduction with
  | zero => exact i.elim0
  | one => cases i using Fin.cases with
    | zero => exact (bind_pure _).symm
    | succ j => exact j.elim0
  | more k _ ih => cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      let S := L.sum hc (X 0) (choice hc (Fin.tail X))
      change (Expr.eval ht L M (tag hc (Fin.tail X) j a) γ ρ >>= fun v => pure (S.symm (.inr v))) = _
      rw [ih]
      simp only [bind_assoc, pure_bind]
      rfl

set_option backward.isDefEq.respectTransparency false in
omit [HasProduct τ] [HasUnit τ] [ProductModel D] [UnitModel D] in
private theorem variants_left (X : Fin (k + 2) → τ) (x : D (choice hc X)) (v : D (X 0))
    (h : L.sum hc (X 0) (choice hc (Fin.tail X)) x = .inl v) :
    variants L hc X x = ⟨0, v⟩ := by
  simp only [variants, Equiv.trans_apply]
  erw [h]
  rfl

set_option backward.isDefEq.respectTransparency false in
omit [HasProduct τ] [HasUnit τ] [ProductModel D] [UnitModel D] in
private theorem variants_right (X : Fin (k + 2) → τ) (x : D (choice hc X))
    (v : D (choice hc (Fin.tail X)))
    (h : L.sum hc (X 0) (choice hc (Fin.tail X)) x = .inr v) :
    variants L hc X x = ⟨(variants L hc (Fin.tail X) v).1.succ, (variants L hc (Fin.tail X) v).2⟩ := by
  simp only [variants, Equiv.trans_apply]
  erw [h]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem eval_dispatch (M : Model D P) (X : Fin k → τ) (e : Expr t P Γ β (choice hc X)) (b : Arms t P Γ β X B)
    (γ : FreeEnv D Γ) (ρ : BoundEnv D β) :
    Expr.eval ht L M (dispatch hc X e b) γ ρ = (Expr.eval ht L M e γ ρ >>= fun x =>
      let y := variants L hc X x
      Expr.eval ht L M (b y.1) γ (ρ.snoc y.2)) := by
  induction k generalizing n with
  | zero =>
    apply congrArg (Expr.eval ht L M e γ ρ >>= ·)
    funext x
    exact (L.zero hc x).elim
  | succ k ih =>
    match k with
    | 0 => rfl
    | 1 =>
      let S := L.sum hc (X 0) (choice hc (Fin.tail X))
      apply congrArg (Expr.eval ht L M e γ ρ >>= ·)
      funext x
      cases h : S x with
      | inl a => rw [variants_left L hc X x a h]; erw [h]; rfl
      | inr a => rw [variants_right L hc X x a h]; erw [h]; rfl
    | _+2 =>
      let T := Fin.tail X
      let S := L.sum hc (X 0) (choice hc T)
      let v : Expr t P Γ (.snoc β (choice hc T)) (choice hc T) := ⟨_, .bv (i := 0)⟩
      apply congrArg (Expr.eval ht L M e γ ρ >>= ·)
      funext x
      cases h : S x with
      | inl a => rw [variants_left L hc X x a h]; erw [h]; rfl
      | inr a =>
        rw [variants_right L hc X x a h]
        erw [h]
        change Expr.eval ht L M (dispatch hc T v (tailArms hc X b)) γ (ρ.snoc a) = _
        rw [ih T v]
        have hv : Expr.eval ht L M v γ (ρ.snoc a) = pure a := rfl
        simp only [hv, pure_bind, tailArms, eval_rename, pull_underBinder]
        rfl

end Proofs
end Silmaril.SSA.IndexedParallel.Lower
