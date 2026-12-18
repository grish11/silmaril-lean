module

public import Silmaril.SSA.NativeRunContracts.Readings
public import Silmaril.SSA.NativeRunContracts.Holdings
import Silmaril.SSA.KrishnaswamiStartedSC.Conc.TotClSound.Thms
import Silmaril.Proofs.SSA.NativeRunContracts.Correspondence

/-! Current SC and moded contracts for Neel Krishnaswami's SSA-v2. -/

public section

namespace SSA.NativeRunContracts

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

/-- Any moded safety structure, with arbitrary operation specifications. -/
theorem safeIn_iff (σ : Specified.Ref.Safety.Moded T O) (j : CJudg T F) :
    (safeContract (fun m => (σ.rel m).toSafeRel) j).Valid ↔ j.SafeIn σ :=
  Proofs.safeIn_iff σ j

end

variable {I : Model A B W} {T : ThrModel I.toInterpretation N} {F : CEffAlg T}

/-- The combined reading factors for any family of relations, even without safety laws. -/
theorem safety_effects_iff (R : Mode → Designated.Ref.SafeRel T) (j : CJudg T F) :
    (validContract R j).Valid ↔ (safeContract R j).Valid ∧ j.Eff :=
  Proofs.safety_effects_iff R j

/-- Current SC safety, including guarded hereditary totality. -/
theorem safe_iff (j : CJudg T F) :
    (safeContract (sc T) j).Valid ↔ V933cfb5a.Ref.CJudg.Safe j :=
  Proofs.safe_iff j

/-- Validity of one triple captures the current safety and effect clauses. -/
theorem valid_iff (j : CJudg T F) :
    (validContract (sc T) j).Valid ↔ V933cfb5a.Ref.CJudg.Valid j :=
  Proofs.valid_iff j

/-- Current SC semantics for both typing modes and both classes of equation. -/
theorem sem_iff (E : Bool → EqSemRuns T) (j : CJudg T F) :
    (semContract (sc T) E j).Valid ↔ V933cfb5a.Ref.CJudg.Sem E j :=
  Proofs.sem_iff E j

/-- Keep the source effect when changing the safety interpretation. -/
theorem validIn_iff {O : Specified.Ref.OpSpecs T} (σ : Specified.Ref.Safety.Moded T O)
    (j : CJudg T F) :
    (validContract (fun m => (σ.rel m).toSafeRel) j).Valid ↔ j.SafeIn σ ∧ j.Eff :=
  Proofs.validIn_iff σ j

/-- The source's `SemIn` takes lifted specifications and the caller's equality. -/
theorem semIn_iff {Sg : Specs I.toInterpretation} (σ : Specified.Ref.Safety.Moded T Sg.lift)
    (E : Bool → EqSemRuns T) (j : CJudg T F) :
    (semContract (fun m => (σ.rel m).toSafeRel) E j).Valid ↔ j.SemIn σ E :=
  Proofs.semIn_iff σ E j

/-- Equality implies safety of both sides under the current SC interpretation. -/
theorem valid_of_sem {E : Bool → EqSemRuns T} {j : CJudg T F}
    (h : (semContract (sc T) E j).Valid) : (validContract (sc T) j).Valid :=
  (valid_iff j).2 (V933cfb5a.Ref.CJudg.Sem.valid ((sem_iff E j).1 h))

end SSA.NativeRunContracts
