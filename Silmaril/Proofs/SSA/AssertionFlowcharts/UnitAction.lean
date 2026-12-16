module

public import Silmaril.SSA.AssertionFlowcharts.UnitAction.Model
public import Silmaril.SSA.AssertionFlowcharts.Thms

public section

namespace Silmaril.SSA.AssertionFlowcharts.UnitAction.Proofs

open _root_.SSA Ref SepAlg AssertionCompleteness

variable (i : World) {Γ : Ctx sig}

theorem typed (P : Assn i.model Γ) :
    Der (specs i.model) i.eff
      (.reg .tot (.arr .unit .top .one) (realize i.model tick) P i.eff.one) := by
  let F : Assn i.model Γ := .top
  have j : Der (specs i.model) i.eff (.reg .tot (.arr .unit .top .one)
      (.app .stoup .unit) (((specs i.model).sp .tick).postAt .unit .unit |>.star F.wk)
      (i.eff.wk (A := .unit) i.eff.one)) :=
    (Der.app .stoup .unit (Fx.one_le _)).conseq (fun _ _ _ => trivial)
  have act := Der.op (Sg := specs i.model) (𝓔 := i.eff) (L := .arr .unit .top .one) (f := .tick) (F := F)
    (ε := i.eff.one) .unit .unit j
  apply act.conseq
  exact fun _ w _ => ⟨emp, w, rfl, trivial, join_comm (join_emp w)⟩

theorem repaired (P : Assn i.model Γ) :
    Repaired (specs i.model) i.eff (.arr .unit .top .one)
      (realize i.model tick) (realize i.model skip) P :=
  normalize (fun _ => rfl) (returns_unit (typed i P) trivial)

theorem agrees : language.Valid i (Γ := []) (l := Exit) () tick skip () := by
  obtain ⟨d, _⟩ := repaired i (Γ := []) .top
  exact Der.sound i.equivariant i.noInvent i.w1 i.w2 i.valid (fun _ _ _ _ h => h.elim) d

theorem separates (e : EffAlg i.model) (L : LTyR i.model Γ Exit)
    {P : Assn i.model Γ} (hp : ∃ γ, (P.sat γ).Nonempty) :
    ¬ ∃ d : Der (specs i.model) e (.eqReg L (realize i.model tick) (realize i.model skip) P),
      ControlEq d := by
  rintro ⟨_, hc⟩
  have h := control_preserves_return i.equivariant i.noInvent i.w1 i.w2 i.valid
    (fun _ _ _ _ h => h.elim) hc
  obtain ⟨γ, w, hw⟩ := hp
  exact op_ne_ret _ _ _ γ _ ((h γ w hw .unit).mpr rfl)

theorem fails (e : EffAlg i.model) : ¬ language.C3At [] Exit i (specs i.model) e := by
  intro h
  have d := h () tick skip () ⟨⟨rfl, rfl⟩, trivial⟩ trivial agrees
  exact separates i (Γ := []) (P := .top) e (.arr .unit .top .one) ⟨.unit, emp, trivial⟩ d

end Silmaril.SSA.AssertionFlowcharts.UnitAction.Proofs
