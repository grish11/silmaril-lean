module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.Packing.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.PackingBinders

/-! # The binder steps of the canonical packing

The environment of a binder body extends the packed environment by one newest
value. Evaluated at the explicit extension `pair (fst x) (pair (snd x) v)`, the
projection paths behave as follows:

- a free path is the old free path at `x`;
- the newest bound path is `v`;
- bound path `j + 1` is the old bound path `j` at `x`.

These are `ext_free`, `ext_bound_zero` and `ext_bound_succ`. The reassociated
pair that the model gives to a `let₁` body, `assoc (pair x v)`, is that
extension (`repack_ext`). `bsubst_substAll` and `substAll_congr` then match the
body's packing with the lifted packing.

- `packLet₁`: the `let₁` step, discharging `Task.packLet₁`.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic

open CategoryTheory
open scoped MonoidalCategory
open Silmaril.Isotope.LetCase.LocallyNameless (HasType Derivation Refinement Tm)
open Silmaril.Isotope.LetIter.Semantics.Categorical (ctxObj boundObj envObj)
open Silmaril.Isotope.LetCase.Semantics.Categorical (denote)
open PackingBinderProofs

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)

local notation "J" => valueInclusion (τ := τ) (Φ := Φ) pe
local notation "M" => nativeTypeModel (τ := τ) (Φ := Φ) pe

/-- **The `let₁` step of the packing induction.** -/
theorem packLet₁ : Task.packLet₁ (τ := τ) (Φ := Φ) pe := by
  unfold Task.packLet₁
  intro ν _ Γ n β a b A B ha hb iha ihb
  rw [denote_let₁, iha, ihb]
  have hpa := pack_hasType pe ha.toHasType
  have hpb := pack_hasType pe hb.toHasType
  change LetIter.ProofRelevant.Semantics.Categorical.bind J
    (Quotient.mk _ ⟨pack Γ a, hpa⟩ : (envObj M Γ β).obj ⟶ ⟨A⟩)
    (Quotient.mk _ ⟨.let₁ assocTm (Tm.underBinder (pack Γ b)),
      .let₁ assocTm_hasType (HasType.underBinder hpb)⟩ :
        ((envObj M Γ β) ⊗ nativeObj pe A).obj ⟶ ⟨B⟩) = _
  refine (bind_mk pe (R := envObj M Γ β) (A := nativeObj pe A) (B := nativeObj pe B)
    ⟨pack Γ a, hpa⟩ ⟨_, .let₁ assocTm_hasType (HasType.underBinder hpb)⟩).trans ?_
  apply Quotient.sound
  apply Refinement.equiv
  refine .let₁ (.refl hpa) ((let₁_repack pe hpb).trans ?_)
  rw [pack, PackingProofs.bsubst_substAll]
  have hx : HasType Φ (Ctx.nil : Ctx Empty τ) ((BoundCtx.nil.snoc (envObj M Γ β).obj.ty).snoc A) (.bv 1)
      (envObj M Γ β).obj.ty := .bv (ι := 1)
  have hv : HasType Φ (Ctx.nil : Ctx Empty τ) ((BoundCtx.nil.snoc (envObj M Γ β).obj.ty).snoc A) (.bv 0) A := .bv
  have hQ : HasType Φ (Ctx.nil : Ctx Empty τ) ((BoundCtx.nil.snoc (envObj M Γ β).obj.ty).snoc A)
      (repackTm (Φ := Φ)) (envObj M Γ (β.snoc A)).obj.ty :=
    .let₂ (.pair hx hv) (.let₂ (.bv (ι := 1)) (.pair (.bv (ι := 1)) (.pair .bv (.bv (ι := 2)))))
  have hpQ : LocallyNameless.Pure pe (repackTm (Φ := Φ)) :=
    .let₂ (.pair .bv .bv) (.let₂ .bv (.pair .bv (.pair .bv .bv)))
  have hE := extTm_hasType hx hv
  have hpE := extTm_pure pe (X := (.bv 1 : Tm Empty Φ 2)) (V := .bv 0) .bv .bv
  refine PackingProofs.substAll_congr pe hb.toHasType (fun {x B'} h => ?_) (fun i => ?_)
  · have h₁ := bsubst_one_congr pe hQ hE hpQ hpE (repack_ext pe) (freeVarTm_hasType pe (β.snoc A) h)
    have h₂ := ext_free pe hx hv .bv .bv (ctxPathTm_hasType pe h)
    rw [bsubst_bv_one] at h₂
    exact h₁.trans h₂
  · refine Fin.cases ?_ (fun j => ?_) i
    · have h₁ := bsubst_one_congr pe hQ hE hpQ hpE (repack_ext pe)
        (boundVarTm_hasType pe Γ (β.snoc A) 0)
      exact h₁.trans (ext_bound_zero pe hx hv .bv .bv)
    · have h₁ := bsubst_one_congr pe hQ hE hpQ hpE (repack_ext pe)
        (boundVarTm_hasType pe Γ (β.snoc A) j.succ)
      have h₂ := ext_bound_succ pe hx hv .bv .bv (boundLookupTm_hasType pe β j)
      rw [bsubst_bv_one] at h₂
      exact h₁.trans h₂

end Silmaril.Isotope.LetCase.Syntactic
