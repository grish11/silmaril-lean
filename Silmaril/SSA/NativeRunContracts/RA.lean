module

public import Silmaril.SSA.NativeRunContracts.Thms
public import Silmaril.SSA.KrishnaswamiStartedRA.SafetyRunsTotCl.Thms

/-!
# Interpreting Neel Krishnaswami's erased RA safety on native contracts

The run effects and equation relations stay fixed. Equality of the local
meanings permits arbitrary predicates, code links, frames and premises.
-/

@[expose] public section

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

variable {I : Model A B W} {T : ThrModel I.toInterpretation N} {F : CEffAlg T}
  {Mem : Type} [NomSepAlg A Mem] (R : RAV.Over I.Mt Mem)

/-- The partial and guarded total relations on holdings with an RA view. -/
noncomputable def ra (T : ThrModel I.toInterpretation N) : Mode → Designated.Ref.SafeRel T
  | .part => V63e9a0d7.Ref.raRuns R T
  | .tot => V933cfb5a.Ref.raTotCl R T

/-- These interpretations agree for arbitrary code, input, precondition and postcondition.
Operation specifications are unnecessary here. -/
theorem ra_safety_eq (m : Mode) (known : G → Finset A) (eval : C → G → T.Tr (I.lab l)) :
    safety (ra R T m) known eval = safety (sc T m) known eval := by
  funext g t p q; cases m
  · exact propext V63e9a0d7.Ref.raRuns_validAt_iff
  · exact propext V933cfb5a.Ref.raTotCl_validAt_iff

/-- Even linked native sentences with premises see the same safety and effects. -/
theorem ra_entails_iff (m : Mode) (known : G → Finset A) (eval : C → G → T.Tr (I.lab l))
    (entry : G → Fx) (exit : I.lab l → Fx) (a : Native.Link G (Owned T) (I.lab l) C)
    (H : Set (Sentence a.left)) (b : Sentence a.left) :
    (Native.room (together (safety (ra R T m) known eval) (effects known eval entry exit)) a).Entails H b ↔
      (Native.room (together (safety (sc T m) known eval) (effects known eval entry exit)) a).Entails H b := by
  rw [ra_safety_eq]

theorem ra_safe_eq (j : CJudg T F) : safeContract (ra R T) j = safeContract (sc T) j := by
  cases j <;> simp only [safeContract, regionSafety, labelSafety, ra_safety_eq]

theorem ra_valid_eq (j : CJudg T F) : validContract (ra R T) j = validContract (sc T) j := by
  cases j <;> simp only [validContract, regionSafety, labelSafety, ra_safety_eq, ra_safe_eq]

theorem ra_sem_eq (E : Bool → EqSemRuns T) (j : CJudg T F) :
    semContract (ra R T) E j = semContract (sc T) E j := by
  cases j <;> simp only [semContract, ra_valid_eq]

variable {Sg : Specs I.toInterpretation} (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

/-- The source's moded structure additionally packages laws under valid specifications. -/
theorem ra_safeIn_iff (j : CJudg T F) :
    (safeContract (sc T) j).Valid ↔ j.SafeIn (V933cfb5a.Ref.raRunsTotClSafety R hSg) :=
  (safe_iff j).trans (V933cfb5a.Ref.raRunsTotClSafety_safeIn_iff R hSg j).symm

theorem ra_validIn_iff (j : CJudg T F) :
    (validContract (sc T) j).Valid ↔ j.SafeIn (V933cfb5a.Ref.raRunsTotClSafety R hSg) ∧ j.Eff :=
  (safety_effects_iff _ j).trans (and_congr (ra_safeIn_iff R hSg j) Iff.rfl)

/-- RA changes the safety interpretation. The caller still supplies both run equalities. -/
theorem ra_semIn_iff (E : Bool → EqSemRuns T) (j : CJudg T F) :
    (semContract (sc T) E j).Valid ↔ j.SemIn (V933cfb5a.Ref.raRunsTotClSafety R hSg) E :=
  (sem_iff E j).trans (V933cfb5a.Ref.CJudg.semIn_raRunsTotCl R hSg).symm

end SSA.NativeRunContracts
