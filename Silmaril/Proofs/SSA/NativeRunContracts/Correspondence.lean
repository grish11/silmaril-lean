module

public import Silmaril.SSA.NativeRunContracts.Readings

/-! Current SC and moded contracts for Neel Krishnaswami's SSA-v2. -/

public section

namespace SSA.NativeRunContracts.Proofs

open Nom Designated
open Designated.Ref hiding CJudg CEffAlg
open Designated.SC
open Vff77e904.Ref (CJudg CEffAlg)
open Silmaril.SSA.SeparationInstitution
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W] {S : Sig}
  {B : S.BaseDes} {N : S.ThrDes} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}
  {G C : Type}

section

variable {I : Interpretation A B W} {T : ThrModel I N} {F : CEffAlg T}
  {O : Specified.Ref.OpSpecs T}

theorem safeIn_iff (σ : Specified.Ref.Safety.Moded T O) (j : CJudg T F) :
    (safeContract (fun m => (σ.rel m).toSafeRel) j).Valid ↔ j.SafeIn σ := by
  cases j with
  | reg => exact regionSafety_iff
  | lab => exact labelSafety_iff
  | eqReg => exact both_iff.trans (and_congr regionSafety_iff regionSafety_iff)
  | eqLab => exact both_iff.trans (and_congr labelSafety_iff labelSafety_iff)

end

variable {I : Model A B W} {T : ThrModel I.toInterpretation N} {F : CEffAlg T}

theorem safety_effects_iff (R : Mode → Designated.Ref.SafeRel T) (j : CJudg T F) :
    (validContract R j).Valid ↔ (safeContract R j).Valid ∧ j.Eff := by
  cases j with
  | reg => exact together_iff.trans (and_congr Iff.rfl regionEffects_iff)
  | lab => exact together_iff.trans (and_congr Iff.rfl labelEffects_iff)
  | eqReg | eqLab => exact ⟨fun h => ⟨h, trivial⟩, And.left⟩

theorem safe_iff (j : CJudg T F) :
    (safeContract (sc T) j).Valid ↔ V933cfb5a.Ref.CJudg.Safe j := by
  cases j with
  | reg m => cases m <;> exact regionSafety_iff
  | lab m => cases m <;> exact labelSafety_iff
  | eqReg => exact both_iff.trans (and_congr regionSafety_iff regionSafety_iff)
  | eqLab => exact both_iff.trans (and_congr labelSafety_iff labelSafety_iff)

theorem valid_iff (j : CJudg T F) :
    (validContract (sc T) j).Valid ↔ V933cfb5a.Ref.CJudg.Valid j :=
  (safety_effects_iff (sc T) j).trans (and_congr (safe_iff j) Iff.rfl)

theorem sem_iff (E : Bool → EqSemRuns T) (j : CJudg T F) :
    (semContract (sc T) E j).Valid ↔ V933cfb5a.Ref.CJudg.Sem E j := by
  cases j with
  | reg m L r P ε => exact valid_iff (.reg m L r P ε : CJudg T F)
  | lab m L t K => exact valid_iff (.lab m L t K : CJudg T F)
  | eqReg => exact StandardClosedRuns.Institution.region_iff
  | eqLab => exact StandardClosedRuns.Institution.label_iff

theorem validIn_iff {O : Specified.Ref.OpSpecs T} (σ : Specified.Ref.Safety.Moded T O)
    (j : CJudg T F) :
    (validContract (fun m => (σ.rel m).toSafeRel) j).Valid ↔ j.SafeIn σ ∧ j.Eff :=
  (safety_effects_iff _ j).trans (and_congr (safeIn_iff σ j) Iff.rfl)

theorem semIn_iff {Sg : Specs I.toInterpretation} (σ : Specified.Ref.Safety.Moded T Sg.lift)
    (E : Bool → EqSemRuns T) (j : CJudg T F) :
    (semContract (fun m => (σ.rel m).toSafeRel) E j).Valid ↔ j.SemIn σ E := by
  cases j with
  | reg m L r P ε => exact validIn_iff σ (.reg m L r P ε : CJudg T F)
  | lab m L t K => exact validIn_iff σ (.lab m L t K : CJudg T F)
  | eqReg => exact StandardClosedRuns.Institution.region_iff
  | eqLab => exact StandardClosedRuns.Institution.label_iff

end SSA.NativeRunContracts.Proofs
