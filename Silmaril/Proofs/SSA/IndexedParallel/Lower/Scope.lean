module

public import Silmaril.SSA.IndexedParallel.Lower.Scope
import Silmaril.Proofs.SSA.IndexedParallel.Lower.Interpret
import Silmaril.Proofs.SSA.IndexedParallel.Lower.Relabel
import Silmaril.Proofs.SSA.IndexedParallel.Lower.Sequential

@[expose] public section

namespace Silmaril.SSA.IndexedParallel.Lower

open CategoryTheory Silmaril.Isotope
open Silmaril.Isotope.Institution (InstrSig)
open Parallel (Tier CaseTypes Tm Derivation)
open IndexedProducts (Profile Spelling)

universe u v w

variable {τ ε : Type u} {ν : Type w} [DecidableEq ν]

open Semantics
open Parallel (Control)
open Parallel.Institution (Model observation)

namespace Proofs

variable {D : τ → Type v} {k n m l : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m} {A B : τ}

private def readRef (ρ : BoundEnv D β) (j : Ref β A) : D A := j.2 ▸ ρ j.1

private theorem read_outer (X : Fin k → τ) (ρ : BoundEnv D β) (xs : Values D X) (i : Fin n) :
    readRef (slots D β X (ρ, xs)) ⟨(outer β X).toFun i, (outer β X).typed i⟩ =
      ρ i := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    exact ih (β := .snoc β (X 0)) (Fin.tail X) (ρ.snoc (xs 0)) (Fin.tail xs) i.succ

private theorem read_field (X : Fin k → τ) (ρ : BoundEnv D β) (xs : Values D X) (i : Fin k) :
    readRef (slots D β X (ρ, xs)) (fieldRef β X i) = xs i := by
  induction k generalizing n with
  | zero => exact i.elim0
  | succ k ih =>
    cases i using Fin.cases with
    | zero => exact read_outer (β := .snoc β (X 0)) (Fin.tail X) (ρ.snoc (xs 0)) (Fin.tail xs) 0
    | succ i => exact ih (β := .snoc β (X 0)) (Fin.tail X) (ρ.snoc (xs 0)) (Fin.tail xs) i

theorem pull_outer (X : Fin k → τ) (ρ : BoundEnv D β) (xs : Values D X) :
    pull D (outer β X) (slots D β X (ρ, xs)) = ρ :=
  funext (read_outer X ρ xs)

private theorem pull_withRefs (r : BoundCtx.Renaming β δ) (X : Fin k → τ)
    (f : (i : Fin k) → Ref δ (X i)) (ρ : BoundEnv D δ) :
    pull D (withRefs r X f) ρ = slots D β X (pull D r ρ, fun i => readRef ρ (f i)) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    have e : pull D (snocRef r (f 0)) ρ = (pull D r ρ).snoc (readRef ρ (f 0)) := by
      funext i
      cases i using Fin.cases <;> rfl
    exact (ih (snocRef r (f 0)) (Fin.tail X) (Fin.tail f)).trans
      (congrArg (fun ξ => slots D (.snoc β (X 0)) (Fin.tail X) (ξ, fun i => readRef ρ (f i.succ))) e)

theorem pull_align (X : Fin k → τ) (p : Fin l ≃ Fin k) (ρ : BoundEnv D β) (xs : Values D X) :
    pull D (align β X p) (slots D β X (ρ, xs)) =
      slots D β (X ∘ p) (ρ, fun i => xs (p i)) := by
  simp only [align, pull_withRefs, pull_outer, read_field]

variable [HasProduct τ] [HasUnit τ] {t : Tier} [CaseTypes t τ]
  {P Q : InstrSig τ ε} {Γ : Ctx ν τ}

theorem map_field (σ : P ⟶ Q) (X : Fin k → τ) (i : Fin k) :
    (field (t := t) (Γ := Γ) β X i).map σ = field β X i := by
  unfold field
  exact map_cast σ _ _

theorem map_pack (σ : P ⟶ Q) (X : Fin k → τ) (b : Expr t P Γ (.snoc β (result X)) B) :
    (pack β X b).map σ = pack β X (b.map σ) := by
  have h := map_serial σ X (field (t := t) (Γ := Γ) β X)
  simp only [map_field] at h
  exact congrArg₂ Expr.let₁ h (map_rename σ _ b)

variable [ProductModel D] [UnitModel D] (ht : t ≠ .iter) (L : Control t D Id)

private theorem eval_slotRef {p : Profile} (M : Model D P) (j : Ref β A)
    (γ : FreeEnv D Γ) (ρ : BoundEnv D β) :
    (Term.cast j.2 (.bv j.1) : Term t p P Γ β A).eval L M γ ρ = pure (readRef ρ j) := by
  rcases j with ⟨i, rfl⟩
  rfl

theorem eval_slot {p : Profile} (M : Model D P) (X : Fin k → τ) (i : Fin k)
    (γ : FreeEnv D Γ) (ρ : BoundEnv D β) (xs : Values D X) :
    (Term.slot (p := p) β X i).eval L M γ (slots D β X (ρ, xs)) = pure (xs i) := by
  rw [Term.slot, eval_slotRef, read_field]

private theorem eval_ref (M : Model D P) (j : Ref β A) (γ : FreeEnv D Γ) (ρ : BoundEnv D β) :
    Expr.eval ht L M (Expr.cast j.2 ⟨.bv j.1, .bv⟩) γ ρ = pure (readRef ρ j) := by
  rcases j with ⟨i, rfl⟩
  rfl

theorem eval_field (M : Model D P) (X : Fin k → τ) (i : Fin k)
    (γ : FreeEnv D Γ) (ρ : BoundEnv D β) (xs : Values D X) :
    Expr.eval ht L M (field β X i) γ (slots D β X (ρ, xs)) = pure (xs i) := by
  rw [field, eval_ref, read_field]

set_option backward.isDefEq.respectTransparency false in
theorem eval_serial_pure (M : Model D P) (X : Fin k → τ) (e : Branches t P Γ β X)
    (γ : FreeEnv D Γ) (ρ : BoundEnv D β) (xs : Values D X)
    (h : ∀ i, Expr.eval ht L M (e i) γ ρ = pure (xs i)) :
    Expr.eval ht L M (serial X e) γ ρ = pure ((fields D X).symm xs) := by
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => exact h 0
  | more k _ ih =>
    let s := ProductModel.productEquiv (D := D) (X 0) (result (Fin.tail X))
    change (Expr.eval ht L M (e 0) γ ρ >>= fun a => Expr.eval ht L M (serial (Fin.tail X) (Fin.tail e)) γ ρ >>=
      fun b => pure (s.symm (a, b))) = _
    rw [h, ih (Fin.tail X) (Fin.tail e) (Fin.tail xs) (fun i => h i.succ)]
    simp only [pure_bind]
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem eval_pack (M : Model D P) (X : Fin k → τ) (b : Expr t P Γ (.snoc β (result X)) B)
    (γ : FreeEnv D Γ) (ρ : BoundEnv D β) (xs : Values D X) :
    Expr.eval ht L M (pack β X b) γ (slots D β X (ρ, xs)) = Expr.eval ht L M b γ (ρ.snoc ((fields D X).symm xs)) := by
  let ξ := slots D β X (ρ, xs)
  change (Expr.eval ht L M (serial X (field β X)) γ ξ >>= fun v =>
    Expr.eval ht L M (rename ((outer β X).up _) b) γ (ξ.snoc v)) = _
  rw [eval_serial_pure ht L M X _ γ ξ xs (fun i => eval_field ht L M X i γ ρ xs)]
  rw [pure_bind, eval_rename, pull_up, pull_outer]

theorem sat_unpack_pack (M : Model D P) (X : Fin k → τ) (b : Expr t P Γ (.snoc β (result X)) B) :
    ((observation ht L Γ).obj P).Sat M ((unpack β X (pack β X b)).equate b) := by
  intro γ ξ
  obtain ⟨⟨ρ, x⟩, rfl⟩ := (snocEnv D β (result X)).surjective ξ
  change (unpack β X (pack β X b)).eval ht L M γ (ρ.snoc x) = b.eval ht L M γ (ρ.snoc x)
  rw [eval_unpack]
  change (pack β X b).eval ht L M γ (slots D β X (ρ, fields D X x)) = _
  rw [eval_pack, Equiv.symm_apply_apply]

theorem sat_pack_unpack (M : Model D P) (X : Fin k → τ) (b : Expr t P Γ (scope β X).2 B) :
    ((observation ht L Γ).obj P).Sat M ((pack β X (unpack β X b)).equate b) := by
  intro γ ξ
  obtain ⟨⟨ρ, xs⟩, rfl⟩ := (slots D β X).surjective ξ
  change (pack β X (unpack β X b)).eval ht L M γ (slots D β X (ρ, xs)) = b.eval ht L M γ _
  rw [eval_pack, eval_unpack]
  change b.eval ht L M γ (slots D β X (ρ, fields D X ((fields D X).symm xs))) = _
  rw [Equiv.apply_symm_apply]

theorem sat_packed (M : Model D P) (X : Fin k → τ) (e : Branches t P Γ β X)
    (b : Expr t P Γ (scope β X).2 B) :
    ((observation ht L Γ).obj P).Sat M
      ((letPar X e b).equate ((gather X e).let₁ (unpack β X b))) := by
  intro γ ρ
  change BoundEnv D β at ρ
  change (letPar X e b).eval ht L M γ ρ =
    ((gather X e).eval ht L M γ ρ >>= fun x => (unpack β X b).eval ht L M γ (ρ.snoc x))
  rw [eval_letPar, eval_gather]
  simp only [eval_unpack]

end Proofs
end Silmaril.SSA.IndexedParallel.Lower
