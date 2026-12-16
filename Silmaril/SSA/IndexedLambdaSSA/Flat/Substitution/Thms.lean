module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Substitution.Defs
public import Silmaril.SSA.IndexedLambdaSSA.Semantics.Substitution
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Substitution

/-! # Substitution preserves flat typing and commutes with lowering -/

public section

namespace Silmaril.SSA.IndexedLambdaSSA

open Silmaril.Isotope

universe u v w
variable {Φ : Type u} {τ : Type v} {p : Profile} {n m l k b e : Nat}
  {σ : Fin n → Operand p Φ m} {θ : Nat → Expr p Φ}

theorem Operand.erase_rename {ρ : Fin n → Fin m} {f : Nat → Nat}
    (h : ∀ i, (ρ i).val = f i.val) (a : Operand p Φ n) :
    (a.rename ρ).erase = a.erase.rename f :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Substitution.erase_rename h a

theorem Operand.erase_subst (h : ∀ i, (σ i).erase = θ i.val) (a : Operand p Φ n) :
    (a.subst σ).erase = a.erase.subst θ :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Substitution.erase_subst h a

@[simp] theorem Operand.expand_subst (σ : Fin n → Operand p Φ m) (a : Operand p Φ n) :
    (a.subst σ).expand = a.expand.bsubst (fun i => (σ i).expand) :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Substitution.expand_subst σ a

theorem Operand.related (σ : Fin n → Operand p Φ m) (i : Fin n) : (σ i).erase = toExprSub σ i.val :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Substitution.related σ i

theorem Operand.up_related (h : ∀ i, (σ i).erase = θ i.val) :
    ∀ i, (up σ i).erase = Expr.up θ i.val :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Substitution.up_related h

theorem Flat.toRegion_expand (ι : Fin l → Fin k) (target : Fin k) (r : Flat p Φ l n) :
    (r.toRegion ι target).expand = (r.expandTo ι target).erase :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Substitution.toRegion_expand ι target r

theorem Flat.toRegion_subst (ι : Fin l → Fin k) (target : Fin k) (h : ∀ i, (σ i).erase = θ i.val)
    (r : Flat p Φ l n) : (r.subst σ).toRegion ι target = (r.toRegion ι target).subst θ :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Substitution.toRegion_subst ι target h r

theorem Flat.expandTo_subst (ι : Fin l → Fin k) (target : Fin k) (h : ∀ i, (σ i).erase = θ i.val)
    (r : Flat p Φ l n) :
    ((r.subst σ).expandTo ι target).erase = (r.expandTo ι target).erase.substVars (fun i => (θ i).expand) := by
  rw [← toRegion_expand, toRegion_subst ι target h, Region.expand_subst, toRegion_expand]

theorem FiniteCFG.toRegion_expand (target : Fin (b + e)) (g : FiniteCFG p Φ b e n) :
    (g.toRegion target).expand = (g.expand target).erase := by
  simp only [toRegion, Region.expand, Flat.toRegion_expand, expand, Flat.expand, LambdaSSA.FiniteCFG.erase]

theorem FiniteCFG.toRegion_subst (target : Fin (b + e)) (h : ∀ i, (σ i).erase = θ i.val)
    (g : FiniteCFG p Φ b e n) : (g.subst σ).toRegion target = (g.toRegion target).subst θ := by
  simp only [subst, toRegion, Region.subst, Flat.toRegion_subst _ _ h,
    Flat.toRegion_subst _ _ (Operand.up_related h)]

theorem FiniteCFG.expand_subst (target : Fin (b + e)) (h : ∀ i, (σ i).erase = θ i.val)
    (g : FiniteCFG p Φ b e n) :
    ((g.subst σ).expand target).erase = (g.expand target).erase.substVars (fun i => (θ i).expand) := by
  rw [← toRegion_expand, toRegion_subst target h, Region.expand_subst, toRegion_expand]

theorem FiniteCFG.pad_subst (h : ∀ i, (σ i).erase = θ i.val) (g : FiniteCFG p Φ 0 0 n) :
    (g.subst σ).pad.erase = g.pad.erase.substVars (fun i => (θ i).expand) := by
  simp only [subst, pad, LambdaSSA.FiniteCFG.erase, Flat.expandTo_subst _ _ h, LambdaSSA.Region.substVars]
  rfl

section
variable {α : Type v} {S : Type w} {instr : Φ → Value α → S → Value α → S → Prop}
  {env dst : LambdaSSA.Semantics.Env α} {s t : S} {x : Value α}

theorem FiniteCFG.eval_toRegion (g : FiniteCFG p Φ b e n) (i : Fin e) :
    Region.Eval instr env (g.toRegion (i.natAdd b)) s i.val x t ↔ Eval instr env g s i x t := by
  rw [Region.Eval, toRegion_expand, eval_iff]
  simp only [Fin.val_inj, exists_eq_left']

/-- Substitution agrees with feeding computed values to the open table
if the images have precisely those state-preserving finite outcomes. -/
theorem FiniteCFG.eval_subst (g : FiniteCFG p Φ b e n) (i : Fin e)
    (h : ∀ j, (σ j).erase = θ j.val)
    (values : ∀ j s v t, Expr.Eval instr dst (θ j) s v t ↔ v = env j ∧ t = s) :
    Eval instr dst (g.subst σ) s i x t ↔ Eval instr env g s i x t := by
  rw [← eval_toRegion, toRegion_subst _ h, Region.eval_subst _ values, eval_toRegion]

end

variable [TypeFormers τ] [HasTy Φ τ] {β : BoundCtx τ n} {δ : BoundCtx τ m}

theorem Operand.TypedSub.up (h : Operand.TypedSub β δ σ) (A : τ) :
    Operand.TypedSub (β.snoc A) (δ.snoc A) (Operand.up σ) :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Substitution.typed_up h A

theorem Operand.Typed.subst (h : Operand.TypedSub β δ σ) {a : Operand p Φ n} {A : τ}
    (ha : Operand.Typed β a A) : Operand.Typed δ (a.subst σ) A :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Substitution.typed_operand h ha

theorem Flat.Typed.subst (h : Operand.TypedSub β δ σ) {L : Fin l → τ} {r : Flat p Φ l n}
    (hr : r.Typed L β) : (r.subst σ).Typed L δ :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Substitution.typed_flat h hr

theorem FiniteCFG.Typed.subst (h : Operand.TypedSub β δ σ) {R : Fin b → τ} {D : Fin e → τ}
    {g : FiniteCFG p Φ b e n} (hg : g.Typed β R D) : (g.subst σ).Typed δ R D :=
  ⟨hg.entry.subst h, fun i => (hg.block i).subst (h.up (R i))⟩

end Silmaril.SSA.IndexedLambdaSSA
