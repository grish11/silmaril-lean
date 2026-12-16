module

public import Silmaril.SSA.AnnotatedTransport.Calls.Defs

/-!
# Transporting annotated operation rules

New Silmaril results for Neel Krishnaswami's `ssa-v2`, concurrent model
§5.14 and theorems §6.6 (X1). See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.AnnotatedTransport.Proofs

open Designated.Ref
open SSA.Ref (CRuleD16)
open Specified.Ref (OpSpecs)
open Lockset.Ref (CDerOn)
open Nom SepAlg
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Interpretation A B W} {T : ThrModel I N}

variable {G : OpSpecs T} {Γ : Ctx S} {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)}
  {fresh : Bool}

variable {H : CEffAlg T} {Ax : CAx T} {R : Bool → CRuleD16 → Prop}
  {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
  {P : CAssn T Γ} {Q : CAssn T (S.etrg f :: Γ)}
  {w : Tm S .pure ξ.ctx (S.esrc f)} {r s : CTm T (S.etrg f :: Γ) ξ.c l .reg}

private theorem conseqReg {μ : Mode} {P' : CAssn T Γ} {u : CTm T Γ ξ l .reg} {ε : H.E Γ}
    (ha : Adapts (R false .conseq) P P') (h : CDerOn G H Ax R (.reg μ L u P' ε)) :
    CDerOn G H Ax R (.reg μ L u P ε) := by
  rcases ha with rfl | ⟨hc, he⟩
  · exact h
  · exact .conseq hc μ h he

private theorem conseqEq {b : Bool} {P' : CAssn T Γ} {u u' : CTm T Γ ξ l .reg}
    (ha : Adapts (R b .eqConseq) P P') (h : CDerOn G H Ax R (.eqReg b L u u' P')) :
    CDerOn G H Ax R (.eqReg b L u u' P) := by
  rcases ha with rfl | ⟨hc, he⟩
  · exact h
  · exact .eqConseq hc h he

/-- Recover the requested grade at the original precondition. Only the
composite grade, including the continuation, needs to satisfy the bound. -/
theorem reg {μ : Mode} {ε δ : H.E Γ}
    (hc : R false (if fresh then .opFresh else .op))
    (hm : Fits G f w.lg fresh (R false .conseq) P Q)
    (hg : GradeFits H (R false .subEffectReg) P (H.seq (H.act f w.lg) ε) δ)
    (hr : CDerOn G H Ax R (.reg μ L.wk r Q (H.wk ε))) :
    CDerOn G H Ax R (.reg μ L (.op f w r) P δ) := by
  obtain ⟨a, hp, hq⟩ := hm
  have ht : CDerOn G H Ax R (.reg μ L (.op f w r) P (H.seq (H.act f w.lg) ε)) := by
    apply conseqReg hp
    have hs := conseqReg hq hr
    cases fresh with
    | false => exact .op hc μ a.ann w a.ghost a.side a.exch hs
    | true => exact .opFresh hc μ a.ann w a.ghost (a.freshOp rfl) a.side a.exch hs
  rcases hg with rfl | ⟨hw, he⟩
  · exact ht
  · exact .subEffectReg hw μ ht he

/-- Congruence needs equation consequence at its own flag and no grade bound. -/
theorem eqReg {b : Bool}
    (hc : R b (if fresh then .congOpFresh else .congOp))
    (hm : Fits G f w.lg fresh (R b .eqConseq) P Q)
    (hr : CDerOn G H Ax R (.eqReg b L.wk r s Q)) :
    CDerOn G H Ax R (.eqReg b L (.op f w r) (.op f w s) P) := by
  obtain ⟨a, hp, hq⟩ := hm
  apply conseqEq hp
  have hs := conseqEq hq hr
  cases fresh with
  | false => exact .congOp hc a.ann w a.ghost a.side a.exch hs
  | true => exact .congOpFresh hc a.ann w a.ghost (a.freshOp rfl) a.side a.exch hs

end SSA.AnnotatedTransport.Proofs
