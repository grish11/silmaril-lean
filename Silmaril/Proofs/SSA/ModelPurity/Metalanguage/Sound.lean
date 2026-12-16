module

public import Silmaril.SSA.ModelPurity.Metalanguage.Defs

/-! Soundness for the computational metalanguage of Neel Krishnaswami's *SSA v2* §0.4. -/

public section

universe u v

namespace Silmaril.Proofs.SSA.ModelPurity.Metalanguage

open Silmaril.SSA.ModelPurity.Metalanguage
open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open _root_.SSA

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
variable {T : StrongMonad V} {S : Sig} (I : Interp S T)
variable {Γ Δ A B : Ty S.Base} {H : Equations S}

theorem eval_keep (u : Tm S Γ Δ) (A : Ty S.Base) :
    I.eval (u.keep A) = I.eval u ▷ I.obj A :=
  lift_fst_comp_snd (I.eval u)

theorem eval_mapLast (Γ : Ty S.Base) (v : Tm S A B) :
    I.eval (v.mapLast Γ) = I.obj Γ ◁ I.eval v :=
  lift_fst_snd_comp (I.eval v)

theorem sound (h : I.Validates H) {f g : Tm S Γ A} (d : Derives H f g) :
    I.eval f = I.eval g := by
  induction d with
  | hyp e => exact h e
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik
  | seq _ _ ih ik => exact congrArg₂ (· ≫ ·) ih ik
  | pair _ _ ih ik => exact congrArg₂ lift ih ik
  | branches _ _ ih ik => exact congrArg₂ Distributive.case ih ik
  | bind _ _ ih ik => exact congrArg₂ T.bind ih ik
  | ret _ ih => exact congrArg T.ret ih
  | id_seq f => exact Category.id_comp (I.eval f)
  | seq_id f => exact Category.comp_id (I.eval f)
  | seq_assoc u f g => exact Category.assoc (I.eval u) (I.eval f) (I.eval g)
  | unit_eta f => exact toUnit_unique (I.eval f) _
  | pair_fst f g => exact lift_fst (I.eval f) (I.eval g)
  | pair_snd f g => exact lift_snd (I.eval f) (I.eval g)
  | pair_eta f => exact hom_ext _ (I.eval f) (lift_fst _ _) (lift_snd _ _)
  | zero_eta f => exact Distributive.abort_ext (I.eval f) _
  | inl_branches l r =>
    simp only [Interp.eval, eval_mapLast]
    exact Distributive.inl_case (I.eval l) (I.eval r)
  | inr_branches l r =>
    simp only [Interp.eval, eval_mapLast]
    exact Distributive.inr_case (I.eval l) (I.eval r)
  | sum_eta f =>
    simp only [Interp.eval, eval_mapLast]
    exact Distributive.case_eta (I.eval f)
  | seq_ret u f => exact T.comp_ret (I.eval u) (I.eval f)
  | seq_bind u f g =>
    simp only [Interp.eval, eval_keep]
    exact T.toIndexedFreyd.reidx_bind (I.eval u) (I.eval f) (I.eval g)
  | ret_bind f g => exact T.toIndexedFreyd.pure_bind (I.eval f) (I.eval g)
  | bind_ret f => exact T.toIndexedFreyd.bind_pure (I.eval f)
  | bind_assoc f g k =>
    simp only [Interp.eval, eval_keep]
    exact T.toIndexedFreyd.bind_assoc (I.eval f) (I.eval g) (I.eval k)

end Silmaril.Proofs.SSA.ModelPurity.Metalanguage
