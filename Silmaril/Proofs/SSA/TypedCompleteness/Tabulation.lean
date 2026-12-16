module

public import Silmaril.SSA.TypedCompleteness.Defs
public import Silmaril.Proofs.SSA.TypedCompleteness.Syntax
public import Silmaril.SSA.BaseStructure.Thms

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Proofs

open Nom Ref SSA.Std HeapTypicality FootprintCompleteness
open Silmaril.SSA.AssertionCompleteness (realize fragment heapStraight)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
variable {Sg : Specs (model N)} {L : LTyR (model N) Γ l} {K : LTyR (model N) Γ k}

private theorem wk_substTop {A B : sig.Ty} (L : LTyR (model N) Γ l)
    (v : Tm sig .pure (B :: Γ) A) :
    (L.wk (A := A)).substS (Subst.wk.cons v) = L.wk := by
  induction L with
  | top => rfl
  | prod _ _ ih jh => exact congrArg₂ LTyR.prod ih jh
  | arr C U φ =>
    apply congrArg (fun P => LTyR.arr C P φ)
    apply Assn.ext
    rintro ⟨⟨γ, b⟩, c⟩
    change U.sat ((model N).substEnv Subst.wk (γ, b), c) = U.sat (γ, c)
    rw [Model.substEnv_wk]

-- Each injection preserves support, even when the payload contains pointers.
private theorem left_support {A B : sig.Ty} (δ : (model N).env (A :: Γ)) :
    supp (𝔸 := N) ((model N).substEnv (Subst.wk.cons (.inl (B := B) (.var .z))) δ) = supp δ := by
  obtain ⟨γ, a⟩ := δ
  simp only [Model.substEnv_cons, Model.val, Model.var]
  rw [Model.substEnv_wk, supp_cons]
  refine (supp_cons (I := model N) (A := .sum A B) γ _).trans ?_
  exact congrArg (supp (𝔸 := N) γ ∪ ·) (Res.supp_inl (γ := (model N).ty B) a)

private theorem right_support {A B : sig.Ty} (δ : (model N).env (B :: Γ)) :
    supp (𝔸 := N) ((model N).substEnv (Subst.wk.cons (.inr (A := A) (.var .z))) δ) = supp δ := by
  obtain ⟨γ, b⟩ := δ
  simp only [Model.substEnv_cons, Model.val, Model.var]
  rw [Model.substEnv_wk, supp_cons]
  refine (supp_cons (I := model N) (A := .sum A B) γ _).trans ?_
  exact congrArg (supp (𝔸 := N) γ ∪ ·) (Res.supp_inr (γ := (model N).ty A) b)

private theorem left_post (L : LTyR (model N) Γ l) (K : LTyR (model N) Γ k) :
    (packed (.prod L K)).substS (Subst.wk.cons (.inl (.var .z))) = packed L := by
  apply Assn.ext
  rintro ⟨γ, a⟩
  simp only [packed, Assn.substS, Assn.map, Model.substEnv_cons, Model.val,
    Model.var, LTyR.at]
  rw [Model.substEnv_wk]

private theorem right_post (L : LTyR (model N) Γ l) (K : LTyR (model N) Γ k) :
    (packed (.prod L K)).substS (Subst.wk.cons (.inr (.var .z))) = packed K := by
  apply Assn.ext
  rintro ⟨γ, b⟩
  simp only [packed, Assn.substS, Assn.map, Model.substEnv_cons, Model.val,
    Model.var, LTyR.at]
  rw [Model.substEnv_wk]

theorem typed_tab {r : Reg sig (k.erase :: Γ) l} {m : Mode} {φ : Fx}
    (h : Der Sg (effects N) (.reg m L.wk (realize (model N) r) (packed K) φ)) :
    Der Sg (effects N) (.lab m L (realize (model N) (LTm.tab k r)) (K.set φ)) := by
  induction K with
  | top => exact .top
  | arr => exact .lam (𝓔 := effects N) (ε := φ) h
  | prod K₁ K₂ ih jh =>
    refine .pair (ih ?_) (jh ?_)
    · have d := BaseStructure.der_subst (BaseStructure.heapSubst N) h _ left_support
      simpa only [BaseStructure.subst, BaseStructure.heapSubst, wk_substTop, left_post,
        realize_subst, LTm.substTop] using d
    · have d := BaseStructure.der_subst (BaseStructure.heapSubst N) h _ right_support
      simpa only [BaseStructure.subst, BaseStructure.heapSubst, wk_substTop, right_post,
        realize_subst, LTm.substTop] using d

theorem tab_cong {r s : Reg sig (k.erase :: Γ) l}
    (h : Der Sg (effects N) (.eqReg L.wk (realize (model N) r) (realize (model N) s) (packed K))) :
    Der Sg (effects N)
      (.eqLab L (realize (model N) (LTm.tab k r)) (realize (model N) (LTm.tab k s)) K) := by
  induction K with
  | top => exact .reflLab .top
  | arr => exact .congLam h
  | prod K₁ K₂ ih jh =>
    refine .congPair (ih ?_) (jh ?_)
    · have d := BaseStructure.der_subst (BaseStructure.heapSubst N) h _ left_support
      simpa only [BaseStructure.subst, wk_substTop, left_post, realize_subst, LTm.substTop] using d
    · have d := BaseStructure.der_subst (BaseStructure.heapSubst N) h _ right_support
      simpa only [BaseStructure.subst, wk_substTop, right_post, realize_subst, LTm.substTop] using d

end SSA.TypedCompleteness.Proofs
