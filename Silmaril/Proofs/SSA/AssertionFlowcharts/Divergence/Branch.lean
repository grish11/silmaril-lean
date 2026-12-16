module

public import Silmaril.SSA.AssertionFlowcharts.Divergence.Thms
public import Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Thms
import Silmaril.Proofs.SSA.AssertionFlowcharts.ActiveLoop.Contracts
import Silmaril.SSA.AssertionFlowcharts.Thms

public section

namespace Silmaril.SSA.AssertionFlowcharts.Divergence.Proofs

open _root_.SSA Ref
open AssertionCompleteness (realize)
open ActiveLoop (sig model specs effects Exit active silent branch)

variable {Γ : Ctx sig} (v : Tm sig .pure Γ (.sum .unit .unit))
    {r : Reg sig (.unit :: Γ) Exit}

private noncomputable abbrev left : Assn model Γ :=
  .pure (fun γ => model.val v γ = Sum.inl .unit) (fun π γ h => by rw [model.val_smul, h]; rfl)

private noncomputable abbrev right : Assn model Γ :=
  .pure (fun γ => model.val v γ = Sum.inr .unit) (fun π γ h => by rw [model.val_smul, h]; rfl)

private theorem cover (P : Assn model Γ) : P.Entails ((left v).or (right v)) := by
  intro γ w _
  change model.val v γ = Sum.inl _ ∨ model.val v γ = Sum.inr _
  cases model.val v γ
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem unreachable : ((left v).wk.and (.inrTop v)).Entails .bot := by
  rintro ⟨γ, x⟩ _ ⟨h, k⟩
  change model.val v γ = Sum.inl _ at h
  change model.val v γ = Sum.inr x at k
  exact Sum.inl_ne_inr (h.symm.trans k)

private theorem returns : ReturnsValue (specs model) effects (realize model (branch v r)) (left v) .unit := by
  have dt : Der (specs model) effects (.reg .tot (.arr .unit .top .one)
      (realize model (branch v r)) (left v) (Fx.both .one .one)) := by
    apply Der.case (𝓔 := effects) (ε := Fx.one) (ε' := Fx.one)
    · exact (Der.app .stoup .unit (Fx.one_le _)).conseq (fun _ _ _ => trivial)
    · exact Der.bot.conseq (unreachable v)
  exact returns_unit dt ⟨trivial, trivial⟩

private abbrev InfinitePart (r : Reg sig (.unit :: Γ) Exit) : Prop :=
  Der (specs model) effects (.reg .part (.arr .unit .bot .one) (realize model r) .top Fx.detNb)

private theorem never (hr : InfinitePart r) :
    Nonreturning (specs model) effects (realize model (branch v r)) (right v) := by
  have hu : ((right v).wk.and (.inlTop v)).Entails .bot := by
    rintro ⟨γ, x⟩ _ ⟨h, k⟩
    change model.val v γ = Sum.inr _ at h
    change model.val v γ = Sum.inl x at k
    exact Sum.inr_ne_inl (h.symm.trans k)
  refine ⟨.arr .unit .bot .one, Fx.both .one .detNb, ?_, ⟨trivial, trivial⟩, fun _ _ => rfl⟩
  apply Der.case (𝓔 := effects) (ε := Fx.one) (ε' := Fx.detNb)
  · exact Der.bot.conseq hu
  · exact hr.conseq (fun _ _ _ => trivial)

private theorem split (P : Assn model Γ) (h : InfinitePart r) :
    Split (specs model) effects (realize model (branch v r)) P :=
  ⟨left v, right v, .unit, cover v P, returns v, never v h⟩

private theorem changing : InfinitePart (Γ := Γ) active :=
  ActiveLoop.Proofs.active_typed (Fx.le_refl _) _ _

private theorem spinning : InfinitePart (Γ := Γ) silent :=
  ActiveLoop.Proofs.silent_typed _ _

theorem both_split (P : Assn model Γ) :
    Split (specs model) effects (realize model (branch v active)) P ∧
    Split (specs model) effects (realize model (branch v silent)) P :=
  ⟨split v P changing, split v P spinning⟩

theorem repair (P : Assn model Γ) (φ : Fx) :
    Certificate (specs model) effects (.arr .unit .top φ)
      (realize model (branch v active)) (realize model (branch v silent)) P := by
  refine ⟨left v, right v, cover v P, ?_, never v changing, never v spinning⟩
  obtain ⟨d, h⟩ := (ActiveLoop.branch_control_iff effects v (left v) φ).mpr (fun _ ⟨_, hw⟩ => hw)
  exact ⟨d, .control h⟩

end Silmaril.SSA.AssertionFlowcharts.Divergence.Proofs
