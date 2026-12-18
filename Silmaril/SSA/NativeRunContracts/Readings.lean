module

public import Silmaril.SSA.NativeRunContracts.Defs

/-! Separate the local safety and run-effect readings of Neel Krishnaswami's judgments. -/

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

variable {U X : Type} [SepAlg U] {J K : Native.Meaning G U X C}
  {p : G → Set U} {q : G → X → Set U} {t u : C}

theorem together_iff :
    Native.Valid (together J K) (Native.contract p t q) ↔
      Native.Valid J (Native.contract p t q) ∧ Native.Valid K (Native.contract p t q) := by
  simp only [Native.contract_iff, together, forall_and]

theorem both_iff :
    Native.Valid (both J) (Native.contract p (t, u) q) ↔
      Native.Valid J (Native.contract p t q) ∧ Native.Valid J (Native.contract p u q) := by
  simp only [Native.contract_iff, both, forall_and]

end

section

variable {I : Interpretation A B W} {T : ThrModel I N} {R : Designated.Ref.SafeRel T}
  {L : LTyR T.parts Γ l}

theorem regionSafety_iff {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} :
    (region (regionSafety R) L r P).Valid ↔ R.ValidReg L r P :=
  Native.contract_iff _ _ _ _

theorem labelSafety_iff {t : CTm T Γ ξ l (.lab k)} {K : LTyR T.parts Γ k} :
    (label (labelSafety R) L t K).Valid ↔ R.ValidLab L t K :=
  (Native.contract_iff _ _ _ _).trans ⟨fun h γ e => h (γ, e), fun h g => h g.1 g.2⟩

end

variable {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {L : LTyR T.parts Γ l}

theorem regionEffects_iff {δ : Fx} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} :
    (region (regionEffects δ L) L r P).Valid ↔ V4b3f8f5b.SC.CEffRegR L r P δ :=
  (Native.contract_iff _ _ _ _).trans ⟨fun h π hπ γ => h γ π hπ, fun h γ π hπ => h π hπ γ⟩

theorem labelEffects_iff {t : CTm T Γ ξ l (.lab k)} {K : LTyR T.parts Γ k} :
    (label (labelEffects K L) L t K).Valid ↔ V4b3f8f5b.SC.CEffLabR L t K :=
  (Native.contract_iff _ _ _ _).trans ⟨fun h π γ e => h (γ, e) π, fun h g π => h π g.1 g.2⟩

end SSA.NativeRunContracts
