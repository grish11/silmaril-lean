module

public import Silmaril.Proofs.SSA.TypedCompleteness.Core.Cancel

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Core.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}


open FootprintCompleteness (small)

variable {d n e m : ℕ} {r s : R N Γ A} {P : Assn (model N) Γ}

-- Keep small heaps on which both terms already agree. These do
-- not have to be admitted by the original assertion.
@[expose] noncomputable def agree (r s : R N Γ A) : Assn (model N) Γ where
  sat γ := {w | ¬ (model N).M.Faults (r.den γ) w ∧
    (model N).M.out (r.den γ) w = (model N).M.out (s.den γ) w}
  smul_mem π γ w h := by
    have em : (model N).M.Equivariant := Machine.withGhost_equivariant equivariant
    have hr : π • r.den γ = r.den (π • γ) := RTm.den_smul π r γ
    have hs : π • s.den γ = s.den (π • γ) := RTm.den_smul π s γ
    change ¬ (model N).M.Faults (r.den (π • γ)) (π • w) ∧
      (model N).M.out (r.den (π • γ)) (π • w) = (model N).M.out (s.den (π • γ)) (π • w)
    rw [← hr, ← hs, Machine.faults_smul_iff em, Machine.out_smul em, Machine.out_smul em, h.2]
    exact ⟨h.1, rfl⟩

private theorem cover (hr : Block A d n r) (hs : Block A e m s) (h : P.Entails (agree r s)) :
    P.Entails ((small (d + e) (agree r s)).star .top) := by
  intro γ w hw
  obtain ⟨v, g, hj, hb, hv⟩ := shared hr hs (h γ hw).1 (h γ hw).2
  exact ⟨v, g, ⟨hv, hb⟩, trivial, hj⟩

private theorem loose : SubD (I := model N) (Γ := Γ) (.arr A .top .one) ((.arr A .top .one : LTyR _ _ _).star .top) :=
  .arr (fun _ _ _ => trivial) (Fx.one_le _)

theorem total (hr : Block A d n r) (ok : ∀ γ w, w ∈ P.sat γ → ¬ (model N).M.Faults (r.den γ) w) :
    Der (specs N) (effects N) (.reg .tot (.arr A .top .one) r P Fx.detNb) := by
  let H := small (d + d) (agree r r)
  have hn : Named H := named_iff_bounded.mpr ⟨_, fun _ _ h => h.2⟩
  have ho : LocalPost n r H .top := fun _ _ h => ⟨h.1.1, fun _ _ _ _ _ _ => trivial⟩
  exact (((block_total hr hn ho).frameReg .top).narrowReg loose).conseq
    (cover hr hr (fun γ w hw => ⟨ok γ w hw, rfl⟩))

theorem reduce (hr : Block A d n r) (hs : Block A e m s) (h : P.Entails (agree r s))
    (step : ∀ (B : sig.Ty) (Q : Assn (model N) (B :: Γ)), Exact Q → Q.Entails (agree r.wk s.wk) →
      Der (specs N) (effects N) (.eqReg (.arr A .top .one) r.wk s.wk Q)) :
    Der (specs N) (effects N) (.eqReg (.arr A .top .one) r s P) := by
  let H := small (d + e) (agree r s)
  have hn : Named H := named_iff_bounded.mpr ⟨_, fun _ _ hu => hu.2⟩
  obtain ⟨B, Q, hq, he⟩ := hn
  have t : Der (specs N) (effects N) (.eqReg (.arr A .top .one) r s Q.ex) := by
    refine .exEq (step B Q hq ?_)
    rintro ⟨γ, b⟩ w hw
    have hv : w ∈ H.sat γ := he ▸ (show w ∈ Q.ex.sat γ from ⟨b, hw⟩)
    change ¬ (model N).M.Faults ((r.wk (A := B)).den (γ, b)) w ∧
      (model N).M.out ((r.wk (A := B)).den (γ, b)) w = (model N).M.out ((s.wk (A := B)).den (γ, b)) w
    rw [RTm.den_wk, RTm.den_wk]
    exact hv.1
  rw [he] at t
  exact ((t.frameEq .top).narrowEq loose).conseqEq (cover hr hs h)

theorem typedC2_iff_exact : TypedC2 N ↔ ExactC2 N := by
  rw [Direct.typedC2_iff_blocks]
  constructor
  · intro hc Γ A d n e m P r s hr hs _ h
    have tr := total hr (fun γ w hw => (h γ w hw).1)
    have ts := total hs (fun γ w hw hf => (h γ w hw).1 ((Machine.out_eq_iff.mp (h γ w hw).2).1.mpr hf))
    exact hc P r s hr hs (tr.forgetReg.subEffectReg (Fx.le_none _))
      (ts.forgetReg.subEffectReg (Fx.le_none _)) (fun γ w hw => (h γ w hw).2)
  · intro hc Γ A d n e m P r s hr hs tr _ h
    refine reduce hr hs (fun γ w hw => ⟨((Existing.Proofs.sound tr).typ γ w hw _ _ (join_emp w)).1,
      h γ w hw⟩) ?_
    exact fun _ Q hq he => hc Q _ _ (Direct.rename hr Ren.wk) (Direct.rename hs Ren.wk) hq he

theorem one (hr : Block A d n r) (hs : Block A e m s) (hn : n ≤ 1)
    (h : P.Entails (agree r s)) :
    Der (specs N) (effects N) (.eqReg (.arr A .top .one) r s P) := by
  refine reduce hr hs h fun _ _ hp he => HeapTypicality.complete
    (Direct.rename hr Ren.wk) (Direct.rename hs Ren.wk) hp.named (oneLive_of_le hn) ?_ ?_
  · exact fun γ _ hw => ⟨(he γ hw).1, fun _ _ _ _ _ _ => trivial⟩
  · exact fun γ _ hw => (he γ hw).2

theorem one_iff (hr : Block A d n r) (hs : Block A e m s) (hn : n ≤ 1)
    {L : LTyR (model N) Γ (.arr A)} {ε δ : Fx}
    (tr : Der (specs N) (effects N) (.reg .part L r P ε))
    (ts : Der (specs N) (effects N) (.reg .part L s P δ)) :
    EqReg L r s P ↔ Der (specs N) (effects N) (.eqReg L r s P) := by
  refine ⟨fun h => ?_, Existing.Proofs.sound⟩
  obtain ⟨_, _, rfl⟩ := hr.real
  obtain ⟨_, _, rfl⟩ := hs.real
  refine Permissive.change_exits tr ts (one hr hs hn ?_)
  exact fun γ w hw => ⟨(h.1.typ γ w hw _ _ (join_emp w)).1, h.2.2 γ w hw _ _ (join_emp w)⟩

end SSA.TypedCompleteness.Core.Proofs
