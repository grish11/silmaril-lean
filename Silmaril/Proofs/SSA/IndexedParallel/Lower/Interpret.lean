module

public import Silmaril.SSA.IndexedParallel.Lower.Values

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

variable {l : Nat} {δ : BoundCtx τ l}

omit [HasProduct τ] [HasUnit τ] [ProductModel D] [UnitModel D] in
theorem pull_succ (ρ : BoundEnv D β) (a : D A) :
    pull D (.succ β A) (ρ.snoc a) = ρ := rfl

omit [HasProduct τ] [HasUnit τ] [ProductModel D] [UnitModel D] in
theorem pull_up (r : BoundCtx.Renaming β δ) (ρ : BoundEnv D δ) (a : D A) :
    pull D (r.up A) (ρ.snoc a) = (pull D r ρ).snoc a := by
  funext i
  cases i using Fin.cases <;> rfl

omit [HasProduct τ] [HasUnit τ] [ProductModel D] [UnitModel D] in
theorem pull_underBinder (ρ : BoundEnv D β) (a : D A) (b : D B) :
    pull D (.underBinder β A B) ((ρ.snoc a).snoc b) = ρ.snoc b := by
  funext i
  cases i using Fin.cases <;> rfl

omit [HasProduct τ] [HasUnit τ] [ProductModel D] [UnitModel D] in
theorem pull_underTwoBinders (ρ : BoundEnv D β) (a : D A) (b : D B) (c : D C) :
    pull D (.underTwoBinders β A B C) (((ρ.snoc a).snoc b).snoc c) = (ρ.snoc b).snoc c := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => cases j using Fin.cases <;> rfl

private theorem eval_bv (M : Model D P) (i : Fin n) (h : β.get i = A)
    (γ : FreeEnv D Γ) (ρ : BoundEnv D β) :
    Expr.eval ht L M ⟨.bv i, h ▸ .bv⟩ γ ρ = pure (h ▸ ρ i) := by cases h; rfl

set_option backward.isDefEq.respectTransparency false in
theorem eval_rename (M : Model D P) {l : Nat} {δ : BoundCtx τ l}
    (r : BoundCtx.Renaming β δ) (e : Expr t P Γ β A) (γ : FreeEnv D Γ) (ρ : BoundEnv D δ) :
    Expr.eval ht L M (rename r e) γ ρ = Expr.eval ht L M e γ (pull D r ρ) := by
  rcases e with ⟨_, d⟩
  unfold Expr.eval rename
  induction d generalizing l with
  | fv | unit => rfl
  | bv =>
    simp only [Expr.renameTyping, Derivation.denote]
    exact eval_bv ht L M _ _ γ ρ
  | op _ ih | inl _ ih | inr _ ih | abort _ ih =>
    simp only [Expr.renameTyping, Derivation.denote, ih]
  | pair _ _ ih ik | par _ _ ih ik =>
    simp only [Expr.renameTyping, Derivation.denote, ih, ik]
  | let₁ _ _ ih ik | let₂ _ _ ih ik | iter _ _ ih ik =>
    simp only [Expr.renameTyping, Derivation.denote, ih, ik, pull_up]
  | case _ _ _ ih ik il =>
    simp only [Expr.renameTyping, Derivation.denote, ih, ik, il, pull_up]

set_option backward.isDefEq.respectTransparency false in
theorem eval_unpack (M : Model D P) (X : Fin k → τ) (b : Expr t P Γ (scope β X).2 B)
    (γ : FreeEnv D Γ) (ρ : BoundEnv D β) (a : D (result X)) :
    Expr.eval ht L M (unpack β X b) γ (ρ.snoc a) = Expr.eval ht L M b γ (frame D β X (ρ, a)) := by
  induction k using Nat.twoStepInduction generalizing n with
  | zero =>
    change Expr.eval ht L M (rename (.succ β unit) b) γ (ρ.snoc a) = Expr.eval ht L M b γ ρ
    rw [eval_rename, pull_succ]
  | one => rfl
  | more k _ ih =>
    let r := BoundCtx.Renaming.underTwoBinders β (result X) (X 0) (result (Fin.tail X))
    let body := unpack (.snoc β (X 0)) (Fin.tail X) b
    let split := ProductModel.productEquiv (D := D) (X 0) (result (Fin.tail X))
    change ((pure a : M.M _) >>= fun v =>
      Expr.eval ht L M (rename r body) γ (((ρ.snoc a).snoc (split v).1).snoc (split v).2)) = _
    rw [pure_bind, eval_rename, pull_underTwoBinders, frame_step]
    exact ih (Fin.tail X) b (ρ.snoc (split a).1) (split a).2

set_option backward.isDefEq.respectTransparency false in
theorem eval_gather (M : Model D P) (X : Fin k → τ) (e : Branches t P Γ β X)
    (γ : FreeEnv D Γ) (ρ : BoundEnv D β) :
    (gather X e).eval ht L M γ ρ = fork D M.par X (fun i => (e i).eval ht L M γ ρ) := by
  induction k using Nat.twoStepInduction with
  | zero | one => rfl
  | more k _ ih =>
    let T := Fin.tail X
    let pack := (ProductModel.productEquiv (D := D) (X 0) (result T)).symm
    change (M.par ((e 0).eval ht L M γ ρ) ((gather T (Fin.tail e)).eval ht L M γ ρ) >>=
      fun v => pure (pack v)) = _
    rw [ih T]
    rfl

end Proofs
end Silmaril.SSA.IndexedParallel.Lower
