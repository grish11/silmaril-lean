module
public import Silmaril.SSA.RunSoundness.Thms
namespace SSA.RunSoundnessClient
open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Designated.SC.Std hiding eff
open Vff77e904.SC.Std (eff)
open V029ee33c.Ref
open SSA.Std (sigD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

@[expose] public def rules (_ : Bool) (r : V029ee33c.Ref.CRule) : Prop :=
  r = .fixUnif ∨ r = .top ∨ r = .reflLab

private theorem level : ¬ rules false .roInvTot := by
  intro h
  rcases h with h | h | h <;> cases h

@[expose] public def equation : CEqJ (thr Nat) :=
  .lab (Γ := []) (ξ := .nil) .top (.fix .top .top) .top .top

/-- A closed derivation whose final rule really is fixUnif, at either flag. -/
public theorem derives (b : Bool) :
    V029ee33c.Ref.CDerOn (specs Nat).lift (eff Nat) (ax Nat) rules
      (Vff77e904.Ref.CEqJ.judg b equation) := by
  apply V029ee33c.Ref.CDerOn.fixUnif (K := .top) (M' := .top) (h := .top) (t' := .top)
    (Or.inl rfl) .top
  · exact .top (Or.inr (Or.inl rfl)) .part
  · exact .top (Or.inr (Or.inl rfl)) .part
  · exact .top (Or.inr (Or.inl rfl)) .part
  · exact .top (Or.inr (Or.inl rfl)) .part
  · exact .reflLab (Or.inr (Or.inr rfl)) (.top (Or.inr (Or.inl rfl)) .part)

private noncomputable def judgment (b : Bool) : Vff77e904.Ref.CJudg (thr Nat) (eff Nat) :=
  Vff77e904.Ref.CEqJ.judg b equation

private def claims (b : Bool) : Prop :=
  V933cfb5a.Ref.CJudg.Sem (fun _ => poolEqRuns Nat) (judgment b) ∧
  equation.HoldsRuns (poolEqRuns Nat) ∧
  (judgment b).SemIn (V029ee33c.Ref.raRunsTotClSafety (RAV.overT Nat) specs_valid)
    (fun _ => poolEqRuns Nat) ∧
  TotalMode.Ref.CJudg.SemLvl (fun _ => poolEqRuns Nat) (judgment b) ∧
  (judgment b).SemIn (V63e9a0d7.Ref.raRunsSafety (RAV.overT Nat) specs_valid)
    (fun _ => poolEqRuns Nat)

private theorem closed (b : Bool) : claims b :=
  ⟨RunSoundness.SC.Std.CDerOn.sound_std (derives b),
   RunSoundness.SC.Std.CEq.sound_std (derives b),
   RunSoundness.RAV.sound_ra_std (derives b),
   RunSoundness.SC.Std.CDerOn.sound_std_lvl level (derives b),
   RunSoundness.RAV.sound_ra_std_lvl level (derives b)⟩

private theorem bothFlags : claims false ∧ claims true := ⟨closed false, closed true⟩

end SSA.RunSoundnessClient
