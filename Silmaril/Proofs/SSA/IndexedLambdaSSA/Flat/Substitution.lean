module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Substitution.Defs

/-! # Capture substitution across operand binders, switch arms and block parameters -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Substitution

open Silmaril.SSA.IndexedLambdaSSA Silmaril.Isotope
open Morphism.CaseSSA (up_ren_related)

universe u v
variable {Φ : Type u} {τ : Type v} {p : Profile} {n m l k b e : Nat}
  {σ : Fin n → Operand p Φ m} {θ : Nat → Expr p Φ}

theorem erase_rename {ρ : Fin n → Fin m} {f : Nat → Nat}
    (h : ∀ i, (ρ i).val = f i.val) (a : Operand p Φ n) :
    (a.rename ρ).erase = a.erase.rename f := by
  induction a generalizing m f with
  | bv i => exact congrArg Expr.var (h i)
  | op g a ih => exact congrArg (Expr.op g) (ih h)
  | let₁ a r ha hr => exact congrArg₂ Expr.let₁ (ha h) (hr (up_ren_related h))
  | tuple g a ih => exact congrArg (Expr.tuple g) (funext fun i => ih i h)
  | get g i a ih => exact congrArg (Expr.get g i) (ih h)
  | split g a r ha hr => exact congrArg₂ (Expr.split g) (ha h) (hr (up_ren_related (up_ren_related h)))
  | inj g i a ih => exact congrArg (Expr.inj g i) (ih h)
  | matchSum g a r ha hr =>
    exact congrArg₂ (Expr.matchSum g) (ha h) (funext fun i => hr i (up_ren_related h))

theorem up_related (h : ∀ i, (σ i).erase = θ i.val) :
    ∀ i, (Operand.up σ i).erase = Expr.up θ i.val :=
  Fin.cases rfl (fun i => (erase_rename (fun _ => rfl) (σ i)).trans (congrArg (Expr.rename Nat.succ) (h i)))

theorem erase_subst (h : ∀ i, (σ i).erase = θ i.val) (a : Operand p Φ n) :
    (a.subst σ).erase = a.erase.subst θ := by
  induction a generalizing m θ with
  | bv i => exact h i
  | op g a ih => exact congrArg (Expr.op g) (ih h)
  | let₁ a r ha hr => exact congrArg₂ Expr.let₁ (ha h) (hr (up_related h))
  | tuple g a ih => exact congrArg (Expr.tuple g) (funext fun i => ih i h)
  | get g i a ih => exact congrArg (Expr.get g i) (ih h)
  | split g a r ha hr => exact congrArg₂ (Expr.split g) (ha h) (hr (up_related (up_related h)))
  | inj g i a ih => exact congrArg (Expr.inj g i) (ih h)
  | matchSum g a r ha hr =>
    exact congrArg₂ (Expr.matchSum g) (ha h) (funext fun i => hr i (up_related h))

theorem related (σ : Fin n → Operand p Φ m) (i : Fin n) : (σ i).erase = Operand.toExprSub σ i.val := by
  simp [Operand.toExprSub]

theorem expand_subst (σ : Fin n → Operand p Φ m) (a : Operand p Φ n) :
    (a.subst σ).expand = a.expand.bsubst (fun i => (σ i).expand) := by
  apply Morphism.CaseSSA.erase_injective
  rw [Operand.erase_expand, erase_subst (related σ), Expr.expand_subst,
    Morphism.CaseSSA.erase_bsubst _ (fun i => (Operand.toExprSub σ i).expand), Operand.erase_expand]
  intro i
  rw [Operand.erase_expand, related]

theorem toRegion_expand (ι : Fin l → Fin k) (target : Fin k) (r : Flat p Φ l n) :
    (r.toRegion ι target).expand = (r.expandTo ι target).erase := by
  induction r with
  | @switch _ arms f a r ih =>
    cases arms with
    | zero =>
      simp [Flat.toRegion, Region.expand, Expr.expand, Expr.dispatch, Flat.expandTo, Flat.dispatch,
        LambdaSSA.Flat.erase, Morphism.CaseSSA.erase]
    | succ k =>
      simp only [Flat.toRegion, Region.expand, Flat.expandTo, Flat.erase_dispatch, Operand.erase_expand, ih]
  | _ => simp only [Flat.toRegion, Region.expand, Flat.expandTo, LambdaSSA.Flat.erase, Operand.erase_expand, *]

theorem toRegion_subst (ι : Fin l → Fin k) (target : Fin k) (h : ∀ i, (σ i).erase = θ i.val)
    (r : Flat p Φ l n) : (r.subst σ).toRegion ι target = (r.toRegion ι target).subst θ := by
  induction r generalizing m θ with
  | br i a => exact congrArg (Region.br (ι i).val) (erase_subst h a)
  | let₁ a r ih => exact congrArg₂ Region.let₁ (erase_subst h a) (ih (up_related h))
  | split f a r ih => exact congrArg₂ (Region.split f) (erase_subst h a) (ih (up_related (up_related h)))
  | @switch _ arms f a r ih =>
    cases arms with
    | zero =>
      exact congrArg (Region.br target.val)
        (congrArg₂ (Expr.matchSum f) (erase_subst h a) (Subsingleton.elim _ _))
    | succ k =>
      exact congrArg₂ (Region.matchSum f) (erase_subst h a) (funext fun i => ih i (up_related h))

variable [TypeFormers τ] [HasTy Φ τ] {β : BoundCtx τ n} {δ : BoundCtx τ m}

theorem typed_up (h : Operand.TypedSub β δ σ) (A : τ) :
    Operand.TypedSub (β.snoc A) (δ.snoc A) (Operand.up σ) := by
  refine Fin.cases (.var rfl) (fun i => ?_)
  change Expr.Typed (A :: δ.toList) ((σ i).rename Fin.succ).erase (β.get i)
  rw [erase_rename (f := Nat.succ) (fun _ => rfl)]
  exact Expr.Typed.rename (Isotope.SSA.Ren.wk _ A) (h i)

theorem typed_operand (h : Operand.TypedSub β δ σ) {a : Operand p Φ n} {A : τ}
    (ha : Operand.Typed β a A) : Operand.Typed δ (a.subst σ) A := by
  rw [Operand.Typed, erase_subst (related σ) a]
  refine Expr.Typed.subst ?_ ha
  intro i B hi
  obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hi
  have lt : i < n := by simpa using hlt
  let j : Fin n := ⟨i, lt⟩
  have he := Option.some.inj ((β.getElem?_toList j).symm.trans hi)
  exact he ▸ related σ j ▸ h j

theorem typed_flat (h : Operand.TypedSub β δ σ) {L : Fin l → τ} {r : Flat p Φ l n}
    (hr : r.Typed L β) : (r.subst σ).Typed L δ := by
  induction hr generalizing m with
  | br ha => exact .br (typed_operand h ha)
  | let₁ ha _ ih => exact .let₁ (typed_operand h ha) (ih (typed_up h _))
  | split ha _ ih => exact .split (typed_operand h ha) (ih (typed_up (typed_up h _) _))
  | switch A ha _ ih => exact .switch A (typed_operand h ha) (fun j => ih j (typed_up h _))

end Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Substitution
