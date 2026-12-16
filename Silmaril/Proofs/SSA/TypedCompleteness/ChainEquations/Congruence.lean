module

public import Silmaril.Proofs.SSA.TypedCompleteness.Chains.Typing
public import Silmaril.Proofs.SSA.TypedCompleteness.ChainEquations.Chains
public import Silmaril.Proofs.SSA.TypedCompleteness.Permissive.Transport

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.ChainEquations.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}

open Chains (Chain)
open Exchange.Proofs (R X V)

open Chains.Proofs (added typed_op)
open Permissive.Proofs (lift_real)

variable {P : Assn (model N) Γ} {v z : V Γ} {r t : R N (X :: Γ) A}

abbrev EqTop (P : Assn (model N) Γ) (r s : R N Γ A) :=
  Der (specs N) (effects N) (.eqReg (.arr A .top .one) r s P)

private def emit (v : V Γ) : Reg sig Γ (.arr X) := .op .alloc v (.app .stoup (.var .z))

private theorem factor (v : V Γ) (r : Reg sig (X :: Γ) (.arr A)) :
    LEqv (.slet (.lam r) (emit v)) (.op .alloc v r) := by
  refine .trans (.slet_beta _ _) (.op_congr (S := sig) SEOp.alloc (.refl _) ?_)
  have h := LEqv.arr_beta r.wk₁ (.var .z)
  rwa [LTm.wk₁_subst₁_var] at h

private theorem extract (v : V Γ) (hr : Chain r) :
    EqTop P (.op .alloc v r) (.slet (.lam r) (realize (model N) (emit v))) := by
  obtain ⟨u, rfl⟩ := asReal hr
  have d := (top_total (.alloc v hr)).conseq (P' := P) (fun _ _ _ => trivial)
  exact lift_real (.symm (factor v u)) d

-- Genuine action congruence with freshness at the continuation.
-- Use S8 to factor the action through a typed intermediate label.
theorem cong (v : V Γ) (hr : Chain r) (ht : Chain t) (h : EqTop (added v P) r t) :
    EqTop P (.op .alloc v r) (.op .alloc v t) := by
  let M := LTyR.arr X (added v P) Fx.one
  have d : Der (specs N) (effects N) (.reg .part M (realize (model N) (emit v)) P Fx.none) := by
    refine typed_op ?_ (Fx.le_none _)
    refine .conseq (.app .stoup (.var .z) (Fx.one_le _)) ?_
    rintro ⟨γ, x⟩ w hw
    change w ∈ (added v P).sat (γ, (model N).val (Γ := X :: Γ) (.var .z) (γ, x))
    simpa only [Model.val, Model.var] using hw
  have lab : Der (specs N) (effects N) (.eqLab (.arr A .top .one) (.lam r) (.lam t) M) := .congLam h
  exact (extract v hr).transReg ((Der.congSletReg lab d.reflReg).transReg (extract v ht).symmReg)

theorem jump_eq {a b : Tm sig .pure Γ A}
    (he : ∀ γ, (P.sat γ).Nonempty → (model N).val a γ = (model N).val b γ) :
    EqTop P (.app .stoup a) (.app .stoup b) := by
  have d (x : Tm sig .pure Γ A) := (top_total (N := N) (.ret x)).forgetReg.conseq
    (P' := P) (fun _ _ _ => trivial)
  let ret : R N (A :: Γ) A := .app .stoup (.var .z)
  have e (x : Tm sig .pure Γ A) : ret.subst₁ x = .app .stoup x := by
    simp [ret, RTm.subst₁, RTm.subst, Tm.subst, Subst.cons]
  have h := Der.rewrite ret he ((e a).symm ▸ d a) ((e b).symm ▸ d b)
  simpa only [e] using h

theorem change_value (hr : Chain r)
    (he : ∀ γ, (P.sat γ).Nonempty → (model N).val v γ = (model N).val z γ) :
    EqTop P (.op .alloc v r) (.op .alloc z r) := by
  have d (x : V Γ) : Der (specs N) (effects N) (.reg .part (.arr X .top .one)
      (realize (model N) (emit x)) P Fx.detNb) := (top_total (N := N) (.alloc x (.ret (A := X) (.var .z)))).forgetReg.conseq
    (P' := P) (fun _ _ _ => trivial)
  let head : R N (.base .val :: Γ) X := realize (model N) (emit (.var .z))
  have e (x : V Γ) : head.subst₁ x = realize (model N) (emit x) := by
    simp [head, emit, realize, RTm.subst₁, RTm.subst, Tm.subst, Subst.cons, Subst.lift]
  have h := Der.rewrite head he ((e v).symm ▸ d v) ((e z).symm ▸ d z)
  rw [e, e] at h
  have lab : Der (specs N) (effects N) (.eqLab (.arr A .top .one) (.lam r) (.lam r) (.arr X .top .one)) :=
    .congLam (top_total hr).forgetReg.reflReg
  exact (extract v hr).transReg ((Der.congSletReg lab h).transReg (extract z hr).symmReg)

theorem swap (v z : V Γ) {t : R N (X :: X :: Γ) A} (ht : Chain t) :
    EqTop P (.op .alloc v (.op .alloc z.wk t)) (.op .alloc z (.op .alloc v.wk (t.ren Ren.swap))) := by
  obtain ⟨u, rfl⟩ := asReal ht
  rw [SSA.TypedCompleteness.Proofs.realize_ren]
  exact Exchange.permissive v z ht

end SSA.TypedCompleteness.ChainEquations.Proofs
