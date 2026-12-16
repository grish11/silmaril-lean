module

public import Silmaril.SSA.ContextsComparison.Motion.Defs
public import Silmaril.SSA.Krishnaswami.Conc.LawAgree.Thms
import Silmaril.SSA.Krishnaswami.Conc.EffGen.Thms
import Silmaril.SSA.Krishnaswami.Par.GhostAlongTwo.Thms
import Silmaril.Proofs.SSA.ContextsComparison.Motion.Havoc

/-! # Lifting the moving-frame laws to region denotations -/

public section

namespace SSA.ContextsComparison.Motion.Proofs

open Nom Ref SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy}
  {Q : Assn I Γ} {P : CAssn T Γ} {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)}

private theorem base_local (a : (actSigOf S I.base).Act) (la : I.mach.LocalAct a) :
    I.Mt.LocalAct ⟨.inl a.kind, a.arg⟩ := by
  have h := Machine.localAct_base (El := TyDen I.base) la
  exact Machine.only_localAct_of (M := I.M) (𝒜 := Machine.TStep 𝔸 _ _ W) trivial h

private theorem base_noFree (a : (actSigOf S I.base).Act) (nf : NoFree I.mach a) :
    NoFree I.Mt ⟨.inl a.kind, a.arg⟩ := by
  intro h g w B x w' h' ok hj step hj'
  have key (v : W) : I.Mt.step ⟨.inl a.kind, a.arg⟩ v = I.mach.step a v :=
    mt_step_act (I := I) a.kind a.arg v
  rw [key] at ok
  refine nf h g w B x w' h' ok hj ?_ hj'
  rw [Machine.step_op_iff] at step ⊢
  obtain ⟨O, b, eq, mem, sub, da, dw, e⟩ := step
  rw [key] at eq
  rw [ActSig.supp_act] at da
  refine ⟨O, b, eq, mem, sub, ?_, dw, ?_⟩
  · rw [ActSig.supp_act]
    exact da
  · exact congrArg Tree.ret (Tree.ret_inj e)

private theorem den_before {X : Type} (r : CTm T Γ l .reg) (γ : I.env Γ)
    (c : I.T X) (k : X → T.Tr (I.lab l)) (hr : r.den γ = Tree.bind c.thrF k) :
    (CTm.havoc Q r).den γ = Tree.bind (before ((Q.wk (A := .unit)).fam γ) c).thrF k := by
  rw [den_havoc, hr]
  simp only [Model.havocT, before, Tree.thrF_bind, Tree.bind_assoc]
  rfl

private theorem den_after (r : CTm T (S.etrg f :: Γ) l .reg) (γ : I.env Γ) :
    (CTm.op f v (CTm.havoc Q.wk r)).den γ =
      Tree.bind (after ((Q.wk (A := .unit)).fam γ) (I.act f (I.val v γ))).thrF ((CTm.lam r).den γ) := by
  rw [den_op, after, Tree.thrF_bind, Tree.bind_assoc]
  congr 1
  funext y
  change (CTm.havoc Q.wk r).den (γ, y) = _
  rw [den_havoc]
  simp only [Model.havocT, before, Tree.thrF_bind, Tree.thrF_ret, Tree.ret_bind, Tree.bind_assoc]
  rfl

private theorem remainder (sp : Spec I f) {fr : Prop} (valid : sp.Valid fr)
    (e : Tm S .pure Γ sp.G) (pre : P.Entails ((liftA T (Q.star (sp.preAt v e))).star .top))
    {γ : I.env Γ} {q : LPart 𝔸 W T.Fml} (hq : q ∈ P.sat γ) :
    ∃ u p, Join u p q.1.1 ∧ p ∈ Q.sat γ ∧ I.Mt.step ⟨.inl f, I.val v γ⟩ u ≠ none := by
  obtain ⟨_, rest, ⟨p, t, hp, ht, j⟩, _, j'⟩ := state_mem_star (pre γ hq)
  obtain ⟨u, ju, jp⟩ := join_assoc j j'
  obtain ⟨O, ok, _⟩ := valid (I.val v γ) (I.val e γ) t ht rest u ju
  exact ⟨u, p, join_comm jp, hp, ((mt_step_act f _ u).trans ok) ▸ Option.some_ne_none O⟩

/-- §4.8 at the declared precondition of a primitive, with an arbitrary
threaded suffix. Use AgreeAt.teqAt or AgreeAt.poolEqAt with both validities. -/
theorem commute_region (hW : NomSepAlg.W1 𝔸 W) (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (la : ∀ x, I.mach.LocalAct ⟨f, x⟩) (nb : ∀ x w O, I.mach.step ⟨f, x⟩ w = some O → O.Nonempty)
    (nf : ∀ x, NoFree I.mach ⟨f, x⟩) (sp : Spec I f) {fr : Prop} (valid : sp.Valid fr)
    (e : Tm S .pure Γ sp.G) (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (pre : P.Entails ((liftA T (Q.star (sp.preAt v e))).star .top))
    (r : CTm T (S.etrg f :: Γ) l .reg) :
    AgreeAt (CTm.havoc Q (.op f v r)) (.op f v (CTm.havoc Q.wk r)) P := by
  intro γ q hq D hD hpD
  let z := I.val v γ
  let U := (Q.wk (A := .unit)).fam γ
  have sa : supp (⟨.inl f, z⟩ : I.sig.Act) ⊆ D := by
    rw [ActSig.supp_act]
    exact (supp_val (I := I) v γ).trans hD
  have sq : supp U ⊆ D := ((Q.wk (A := .unit)).supp_fam γ).trans hD
  have s : Supports (↑D : Set 𝔸) (I.act f z) := Tree.supports_op (supports_mono sa (supp_supports _))
  refine ⟨I.ty (S.etrg f), inferInstance, before U (I.act f z), after U (I.act f z),
    (CTm.lam r).den γ,
    den_before (Q := Q) (.op f v r) γ (I.act f z) ((CTm.lam r).den γ) (den_op v r γ),
    den_after (Q := Q) (v := v) r γ, sup_before sq s,
    sup_after sq s, funSupports_lam r γ hD, fun _ _ => ?_⟩
  obtain ⟨u, p, j, hp, ok⟩ := remainder sp valid e pre hq
  exact commute hW (Model.mt_equivariant hE) (Model.mt_noInvent hI hW)
    (base_local _ (la z)) (fun w O eq => nb z w O ((mt_step_act f z w).symm.trans eq))
    (base_noFree _ (nf z)) (hd γ) (x := PUnit.unit) hp j ok sq sa (supp_state_sub hpD)

/-- §4.8 for action sequences with a final havoc. No no-free premise. -/
theorem past_region (hW : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (la : ∀ x, I.mach.LocalAct ⟨f, x⟩) (nb : ∀ x w O, I.mach.step ⟨f, x⟩ w = some O → O.Nonempty)
    (sp : Spec I f) {fr : Prop} (valid : sp.Valid fr) (e : Tm S .pure Γ sp.G)
    (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (pre : P.Entails ((liftA T (Q.star (sp.preAt v e))).star .top))
    (r : CTm T (S.etrg f :: Γ) l .reg) :
    AgreeAt (CTm.havoc Q (.op f v (CTm.havoc Q.wk r))) (.op f v (CTm.havoc Q.wk r)) P := by
  intro γ q hq D hD hpD
  let z := I.val v γ
  let U := (Q.wk (A := .unit)).fam γ
  have sa : supp (⟨.inl f, z⟩ : I.sig.Act) ⊆ D := by
    rw [ActSig.supp_act]
    exact (supp_val (I := I) v γ).trans hD
  have sq : supp U ⊆ D := ((Q.wk (A := .unit)).supp_fam γ).trans hD
  have s : Supports (↑D : Set 𝔸) (I.act f z) := Tree.supports_op (supports_mono sa (supp_supports _))
  have s' := sup_after sq s
  refine ⟨I.ty (S.etrg f), inferInstance, before U (after U (I.act f z)), after U (I.act f z),
    (CTm.lam r).den γ,
    den_before (Q := Q) (.op f v (CTm.havoc Q.wk r)) γ (after U (I.act f z)) ((CTm.lam r).den γ)
      (den_after (Q := Q) (v := v) r γ),
    den_after (Q := Q) (v := v) r γ, sup_before sq s',
    s', funSupports_lam r γ hD, fun _ _ => ?_⟩
  obtain ⟨u, p, j, hp, ok⟩ := remainder sp valid e pre hq
  exact past hW hW2 (Model.mt_equivariant hE) hI
    (base_local _ (la z)) (fun w O eq => nb z w O ((mt_step_act f z w).symm.trans eq))
    (hd γ) (x := PUnit.unit) hp j ok sq sa (supp_state_sub hpD)

end SSA.ContextsComparison.Motion.Proofs
