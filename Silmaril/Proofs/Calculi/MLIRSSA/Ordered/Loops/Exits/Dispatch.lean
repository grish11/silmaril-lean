module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Exits.Defs

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Exits.Proofs

open Silmaril.SSA.RVSDG (Dialect)
open Silmaril.SSA.RVSDG.MLIR.Graph.Feedback (Code)

variable {V : Type} {D : Dialect.{0,0} V PUnit} (M : Model D) {g : Scope V} {b : Row V}

private theorem dispatch {S : SSA.Sig} (I : SSA.Interp S SSA.TypeModel.rel.{0})
    {Γ : SSA.Ctx S} {A B : S.Ty} (v : SSA.Tm S .imp Γ (.sum A B)) (d : I.ctx Γ) :
    I.interpL (SSA.Rgn.case v (.br (.s .z) (.var .z)) (.br .z (.var .z)) :
      SSA.Rgn S Γ [B, A]).tr d = record '' I.interp v d := by
  rw [SSA.Rgn.tr, I.interpL_C]
  simp only [SSA.Interp.interpL, I.interpL_ren, I.ren_lift, I.ren_wk, SSA.Rgn.tr,
    SSA.LTm.proj, SSA.Interp.interpP, I.var_z]
  change {y | ∃ x ∈ I.interp v d,
    y ∈ Sum.elim (fun e => ({Sum.inl (Sum.inr e)} : Set ((PEmpty ⊕ I.ty A) ⊕ I.ty B)))
      (fun r => {Sum.inr r}) x} = _
  ext y
  exact exists_congr fun x => and_congr_right fun _ => by cases x <;> exact eq_comm

theorem tree_value (c : Code D g b) (env : Env M g) (s : M.State) :
    (interpretation M).interpL (tree c).tr (.unit, (env, s)) = record '' run M c env s := by
  erw [tree, dispatch, lower_correct]
  rfl

private theorem record_injective {E X : Type} : Function.Injective (@record E X) := by
  intro x y h
  cases x <;> cases y <;> simp_all [record]

theorem tree_satisfaction (c d : Code D g b) :
    (interpretation M).interpL (tree c).tr = (interpretation M).interpL (tree d).tr ↔
      run M c = run M d := by
  constructor
  · intro h
    funext env s
    have e := (tree_value M c env s).symm.trans
      ((congrFun h (.unit, (env, s))).trans (tree_value M d env s))
    exact record_injective.image_injective e
  · intro h
    funext x
    obtain ⟨⟨⟩, env, s⟩ := x
    erw [tree_value, tree_value, h]

end Silmaril.MLIRSSA.Ordered.Loops.Exits.Proofs
