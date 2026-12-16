module

public import Silmaril.Proofs.SSA.AssertionFlowcharts.ActiveLoop.Invariant
public import Silmaril.Proofs.SSA.AssertionFlowcharts.ActiveLoop.Outcome
import Mathlib.Data.Finset.Lattice.Fold

public section

namespace Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Proofs

open _root_.SSA

open Ref Nom SepAlg AssertionCompleteness

local notation "I" => ActiveLoop.model
local notation "p" => select ActiveLoop.model.M
variable {Γ : Ctx sig} {l k j j' : sig.LTy}

private theorem not_stopped (γ : model.env Γ) (i : ℕ) :
    ¬ Stops p ((realize I active).den γ) i := by
  rintro ⟨j, q⟩
  have h := unfolds γ
  generalize he : (realize I active).den γ = t at q
  generalize hz : (none : Option PUnit) = z at q
  induction q with
  | ret => cases hz
  | bot => exact Tree.bot_ne_node _ _ (he.symm.trans h)
  | node sel _ ih =>
    have eq := h.symm.trans he
    obtain rfl := Tree.node_act_inj eq
    obtain rfl := Tree.node_inj eq
    exact ih rfl hz

theorem different (γ : model.env Γ) (i : ℕ) :
    ¬ Same p ((realize I active).den γ) ((realize I ActiveLoop.silent).den γ) i := by
  intro h
  apply not_stopped γ i
  apply h.stops.mpr
  rw [show (realize I ActiveLoop.silent).den γ = ⊥ from spin_den γ]
  exact ⟨_, .bot ..⟩

theorem branch_separates (e : EffAlg I) {L : LTyR I Γ Exit} {P : Assn I Γ}
    (t : Tm sig .pure Γ (.sum .unit .unit))
    (hp : ∃ γ, (P.sat γ).Nonempty ∧ model.val t γ = .inr .unit) :
    ¬ ∃ d : Der (specs I) e (.eqReg L (realize I (branch t active)) (realize I (branch t ActiveLoop.silent)) P),
      ControlEq d := by
  rintro ⟨_, h⟩
  obtain ⟨γ, ⟨w, hw⟩, ht⟩ := hp
  obtain ⟨b, pass⟩ := invariant h
  let i := b + (supp (𝔸 := ℕ) γ).sup id + 1
  have large : b ≤ i := by dsimp [i]; omega
  have small : Small i γ := by
    intro a ha
    have le : a ≤ (supp (𝔸 := ℕ) γ).sup id := Finset.le_sup (f := id) ha
    exact Finset.mem_range.mpr (by dsimp [i]; omega)
  have eq := pass b le_rfl γ w hw i large small
  simp only [branch, realize, RTm.den, ht] at eq
  exact different (Γ := .unit :: Γ) (γ, .unit) i eq

/-- In the changing model the control equation exists exactly when
the test never enters the loop on admissible inputs. -/
theorem branch_control_iff (e : EffAlg model) (v : Tm sig .pure Γ (.sum .unit .unit))
    (P : Assn model Γ) (φ : Fx) :
    (∃ d : Der (specs model) e (.eqReg (.arr .unit .top φ)
      (realize model (branch v active)) (realize model (branch v ActiveLoop.silent)) P), ControlEq d) ↔
    ∀ γ, (P.sat γ).Nonempty → model.val v γ = .inl .unit := by
  constructor
  · intro d γ hw
    cases ht : model.val v γ with
    | inl _ => rfl
    | inr _ => exact (branch_separates e v ⟨γ, hw, ht⟩ d).elim
  · intro h
    have hp : (P.wk.and (.inrTop v)).Entails .bot := by
      rintro ⟨γ, x⟩ w ⟨hw, he⟩
      exact Sum.inl_ne_inr ((h γ ⟨w, hw⟩).symm.trans he)
    let L : LTyR model Γ Exit := .arr .unit .top .one
    have j : Der (specs model) e (.reg .part L.wk (.app .stoup .unit)
        (P.wk.and (.inlTop v)) e.one) :=
      (Der.app .stoup .unit (Fx.one_le _)).conseq (fun _ _ _ => trivial)
    have d : ∃ d : Der (specs model) e (.eqReg L
        (realize model (branch v active)) (realize model (branch v ActiveLoop.silent)) P), ControlEq d :=
      ⟨_, (ControlEq.reflReg (d1 := j)).congCase
        (ControlEq.botEq.conseqEq (h2 := hp)) (h1 := fun _ => rfl)⟩
    obtain ⟨d₁, q⟩ := d
    exact ⟨_, q.effEq (d1 := d₁) (L' := .arr .unit .top φ) (h2 := rfl)⟩

theorem separates (e : EffAlg I) {L : LTyR I Γ Exit} {P : Assn I Γ}
    (hp : ∃ γ, (P.sat γ).Nonempty) :
    ¬ ∃ d : Der (specs I) e (.eqReg L (realize I (tested active)) (realize I (tested ActiveLoop.silent)) P),
      ControlEq d := by
  obtain ⟨γ, hw⟩ := hp
  exact branch_separates e (Tm.pop (S := sig) () .unit) ⟨γ, hw, by simp only [Model.val]⟩

theorem active_units : unitActions (tested (Γ := []) active) :=
  ⟨trivial, trivial, trivial, ⟨rfl, rfl⟩, trivial⟩

theorem silent_units : unitActions (tested (Γ := []) ActiveLoop.silent) :=
  ⟨trivial, trivial, trivial, trivial⟩

theorem enabled_valid (i : World) :
    language.Valid i (Γ := []) (l := Exit) () (tested active) (tested ActiveLoop.silent) () :=
  tested_eq (ready_all i.enabled)

theorem partial_valid (i : Interpretation sig) :
    partialLanguage.Valid i (Γ := []) (l := Exit) () (tested active) (tested ActiveLoop.silent) () :=
  tested_eq (fun _ _ h => h)

theorem fails (e : EffAlg I) : ¬ language.C3At [] Exit changing (specs I) e := by
  intro h
  have d := h () _ _ () active_units silent_units enabled_valid
  exact separates (Γ := []) (P := .top) (L := .arr .unit .top .none) e ⟨.unit, emp, trivial⟩ d

theorem partial_fails (e : EffAlg I) :
    ¬ partialLanguage.C3At [] Exit changing.toInterpretation (specs I) e := by
  intro h
  have d := h () _ _ () active_units silent_units partial_valid
  exact separates (P := ready I []) (L := .arr .unit .top .none) e
    ⟨.unit, emp, ready_all changing.enabled _ trivial⟩ d

end Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Proofs
