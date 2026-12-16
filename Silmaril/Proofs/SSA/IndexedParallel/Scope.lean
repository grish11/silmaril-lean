module

public import Silmaril.SSA.IndexedParallel.Coherence

public import Silmaril.SSA.IndexedParallel.Renaming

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
open LetParIter (pullBound)
variable {m l : Nat} {δ : BoundCtx τ m}

private def readRef (ρ : BoundDen β) (j : Ref β A) : TyDen A :=
  Model.transport TyDen j.2 (BoundDen.get ρ j.1)

private theorem read_outer (X : Fin k → τ) (ρ : BoundDen β) (xs : Values X) (i : Fin n) :
    readRef (slots β X (ρ, xs)) ⟨(outer β X).toFun i, (outer β X).typed i⟩ =
      BoundDen.get ρ i := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    exact ih (β := .snoc β (X 0)) (Fin.tail X) (ρ, xs 0) (Fin.tail xs) i.succ

private theorem read_field (X : Fin k → τ) (ρ : BoundDen β) (xs : Values X) (i : Fin k) :
    readRef (slots β X (ρ, xs)) (fieldRef β X i) = xs i := by
  induction k generalizing n with
  | zero => exact i.elim0
  | succ k ih =>
    cases i using Fin.cases with
    | zero => exact read_outer (β := .snoc β (X 0)) (Fin.tail X) (ρ, xs 0) (Fin.tail xs) 0
    | succ i => exact ih (β := .snoc β (X 0)) (Fin.tail X) (ρ, xs 0) (Fin.tail xs) i

private theorem env_ext (ρ ξ : BoundDen β) (h : ∀ i, BoundDen.get ρ i = BoundDen.get ξ i) :
    ρ = ξ := by
  induction β with
  | nil => rfl
  | snoc β A ih => exact Prod.ext (ih _ _ (fun i => h i.succ)) (h 0)

theorem pull_outer (X : Fin k → τ) (ρ : BoundDen β) (xs : Values X) :
    pullBound (outer β X) (slots β X (ρ, xs)) = ρ := by
  apply env_ext _ _ fun i => ?_
  rw [LetParIter.get_pullBound]
  exact read_outer X ρ xs i

private theorem pull_withRefs (r : BoundCtx.Renaming β δ) (X : Fin k → τ)
    (f : (i : Fin k) → Ref δ (X i)) (ρ : BoundDen δ) :
    pullBound (withRefs r X f) ρ = slots β X (pullBound r ρ, fun i => readRef ρ (f i)) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => exact ih (snocRef r (f 0)) (Fin.tail X) (Fin.tail f)

theorem pull_align (X : Fin k → τ) (p : Fin l ≃ Fin k) (ρ : BoundDen β) (xs : Values X) :
    pullBound (align β X p) (slots β X (ρ, xs)) =
      slots β (X ∘ p) (ρ, fun i => xs (p i)) := by
  simp only [align, pull_withRefs, pull_outer, read_field]

private theorem eval_ref (M : Model P) (j : Ref β A) (γ : CtxDen Γ) (ρ : BoundDen β) :
    M.eval (Expr.cast j.2 ⟨.bv j.1, .bv⟩) γ ρ = M.pure (readRef ρ j) := by
  rcases j with ⟨i, rfl⟩
  rfl

theorem eval_field (M : Model P) (X : Fin k → τ) (i : Fin k)
    (γ : CtxDen Γ) (ρ : BoundDen β) (xs : Values X) :
    M.eval (field β X i) γ (slots β X (ρ, xs)) = M.pure (xs i) := by
  rw [field, eval_ref, read_field]

theorem eval_letPar_reindex (M : Model P) (X : Fin k → τ) (e : Branches P Γ β X)
    (p : Fin l ≃ Fin k) (b : Expr P Γ (scope β (X ∘ p)).2 B) (γ : CtxDen Γ) (ρ : BoundDen β) :
    M.eval (letPar (X ∘ p) (fun i => e (p i)) b) γ ρ =
      M.eval (letPar X e (rename (align β X p) b)) γ ρ := by
  rw [eval_letPar_flat, eval_letPar_flat]
  let Y i := TyDen (X i)
  let a i := M.eval (e i) γ ρ
  change (fork M.pairing (Y ∘ p) (fun i => a (p i)) >>= _) = _
  rw [← fork_reindex]
  refine (bind_map_left (fun x : Values X => fun i => x (p i)) (fork M.pairing Y a)
    (fun xs => M.eval b γ (slots β (X ∘ p) (ρ, xs)))).trans ?_
  simp only [eval_rename, pull_align]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem eval_serial_pure (M : Model P) (X : Fin k → τ) (e : Branches P Γ β X)
    (γ : CtxDen Γ) (ρ : BoundDen β) (xs : Values X)
    (h : ∀ i, M.eval (e i) γ ρ = M.pure (xs i)) :
    M.eval (serial X e) γ ρ = M.pure ((fields X).symm xs) := by
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => exact h 0
  | more k _ ih =>
    let s := TypeModel.productEquiv (X 0) (result (Fin.tail X))
    change (M.eval (e 0) γ ρ >>= fun a => M.eval (serial (Fin.tail X) (Fin.tail e)) γ ρ >>=
      fun b => pure (s.symm (a, b))) = _
    rw [h, ih (Fin.tail X) (Fin.tail e) (Fin.tail xs) (fun i => h i.succ)]
    simp only [Model.pure, pure_bind]
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem eval_pack (M : Model P) (X : Fin k → τ) (b : Expr P Γ (.snoc β (result X)) B)
    (γ : CtxDen Γ) (ρ : BoundDen β) (xs : Values X) :
    M.eval (pack β X b) γ (slots β X (ρ, xs)) = M.eval b γ (ρ, (fields X).symm xs) := by
  let ξ := slots β X (ρ, xs)
  change (M.eval (serial X (field β X)) γ ξ >>= fun v =>
    M.eval (rename ((outer β X).up _) b) γ (ξ, v)) = _
  rw [eval_serial_pure M X _ γ ξ xs (fun i => eval_field M X i γ ρ xs)]
  rw [Model.pure, pure_bind, eval_rename, LetParIter.pullBound_up, pull_outer]

theorem sat_unpack_pack (M : Model P) (X : Fin k → τ) (b : Expr P Γ (.snoc β (result X)) B) :
    Sat M ⟨Γ, _, _, B, unpack β X (pack β X b), b⟩ := by
  rintro γ ⟨ρ, x⟩
  change M.eval (unpack β X (pack β X b)) γ (ρ, x) = _
  rw [eval_unpack]
  change M.eval (pack β X b) γ (slots β X (ρ, fields X x)) = _
  rw [eval_pack, Equiv.symm_apply_apply]

theorem sat_pack_unpack (M : Model P) (X : Fin k → τ) (b : Expr P Γ (scope β X).2 B) :
    Sat M ⟨Γ, _, _, B, pack β X (unpack β X b), b⟩ := by
  apply (sat_unpack_iff M X _ _).mp
  exact sat_unpack_pack M X (unpack β X b)

theorem eval_letPar_pack (M : Model P) (X : Fin k → τ) (e : Branches P Γ β X)
    (b : Expr P Γ (.snoc β (result X)) B) (γ : CtxDen Γ) (ρ : BoundDen β) :
    M.eval (letPar X e (pack β X b)) γ ρ = M.eval ((gather X e).let₁ b) γ ρ := by
  rw [← eval_packed]
  exact congrArg (M.bind (M.eval (gather X e) γ ρ))
    (funext fun a => sat_unpack_pack M X b γ (ρ, a))

omit [Subtyping τ] [TypeModel τ] [Bot ε] in
theorem map_serial (σ : P ⟶ Q) (X : Fin k → τ) (e : Branches P Γ β X) :
    (serial X e).map σ = serial X (fun i => (e i).map σ) := by
  induction k using Nat.twoStepInduction with
  | zero | one => rfl
  | more k _ ih => exact congrArg (Expr.pair ((e 0).map σ)) (ih _ _)

omit [Subtyping τ] [TypeModel τ] [Bot ε] in
theorem map_field (σ : P ⟶ Q) (X : Fin k → τ) (i : Fin k) :
    (field (Γ := Γ) β X i).map σ = field β X i := by
  unfold field
  exact map_cast σ _ _

omit [Subtyping τ] [TypeModel τ] [Bot ε] in
theorem map_pack (σ : P ⟶ Q) (X : Fin k → τ) (b : Expr P Γ (.snoc β (result X)) B) :
    (pack β X b).map σ = pack β X (b.map σ) := by
  have h := map_serial σ X (field (Γ := Γ) β X)
  simp only [map_field] at h
  exact congrArg₂ Expr.let₁ h (map_rename σ _ b)

end Proofs
end Silmaril.SSA.IndexedParallel
