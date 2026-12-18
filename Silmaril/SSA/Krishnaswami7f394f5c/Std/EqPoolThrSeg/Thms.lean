module

public import Silmaril.SSA.Krishnaswami7f394f5c.Std.UnifStdSeg.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Std.EqPoolHoles.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Std.EqPoolRoCut.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Std.EqPoolThr.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Std.EqTEqCtx.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Std.LePool.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Std.UnitPred.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Std/EqPoolThrSeg
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V7f394f5c.SC.Std

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Designated.SC.Std hiding eff
open Vff77e904.SC.Std (eff)
open V029ee33c.Ref
open SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem CEq.ctxEqR_std_seg {R : Bool → CRule → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hDet : R true .det → (RunOrder.SC.Std.poolEq 𝔸).DetSound (effSem 𝔸))
    {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ k}
    {r r' : CTm (thr 𝔸) Γ ξ k .reg}
    {P : CAssn (thr 𝔸) Γ} (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg true L r r' P)) :
    Pool.Fill.CtxEqR (model 𝔸).Mt (thr 𝔸).sem (regTy L P) ∅ (regFill r) (regFill r') :=
  SSA.V029ee33c.SC.Std.CEq.ctxEqR_std_seg hA1 hEE hDet (fun _ => SSA.V7f394f5c.SC.Std.unif_std_seg) h

theorem CEq.ctxEq_std_of_thr_seg {R : Bool → CRule → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hDet : R true .det → (RunOrder.SC.Std.poolEq 𝔸).DetSound (effSem 𝔸))
    (hThr : Vff77e904.Ref.PoolThreadLaws (thr 𝔸) (effSem 𝔸) (eff 𝔸)) {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg true L r r' P)) :
    Pool.Fill.CtxEqRev (model 𝔸).Mt (thr 𝔸).sem (regTy L P) ∅ (regFill r) (regFill r') :=
  SSA.V029ee33c.SC.Std.CEq.ctxEq_std_of_thr_seg hA1 hEE hDet
    (fun _ => SSA.V7f394f5c.SC.Std.unif_std_seg) hThr h

theorem CEq.ctxEq_std_seg {R : Bool → CRule → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hDet : R true .det → (RunOrder.SC.Std.poolEq 𝔸).DetSound (effSem 𝔸))
    {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ k}
    {r r' : CTm (thr 𝔸) Γ ξ k .reg}
    {P : CAssn (thr 𝔸) Γ} (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg true L r r' P)) :
    Pool.Fill.CtxEqRev (model 𝔸).Mt (thr 𝔸).sem (regTy L P) ∅ (regFill r) (regFill r') :=
  SSA.V029ee33c.SC.Std.CEq.ctxEq_std_seg hA1 hEE hDet (fun _ => SSA.V7f394f5c.SC.Std.unif_std_seg) h

theorem CEq.out_ctx_std_seg {R R' : Bool → CRule → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab) (hA1' : ∀ b, ¬ R' b .acquire1)
    (hEE' : ¬ R' true .eqEffectReg ∧ ¬ R' true .eqEffectLab)
    (hDet : R true .det → (RunOrder.SC.Std.poolEq 𝔸).DetSound (effSem 𝔸))
    {Γ' : Ctx sigD16} {ξ' : Comp Γ'} {l' : sigD16.LTy} {L' : LTyR (thr 𝔸).parts Γ' l'}
    {r r' : CTm (thr 𝔸) Γ' ξ' l' .reg} {P' : CAssn (thr 𝔸) Γ'}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg true L' r r' P'))
    {Γ : Ctx sigD16} {ξ : Comp Γ} {l : sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ l}
    {C : CCtx (thr 𝔸) Γ' ξ' l' Γ ξ l .reg} {P : CAssn (thr 𝔸) Γ}
    (hC : V029ee33c.Ref.CCtxDer (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R' L' P' (.reg L C P))
    (γ : (model 𝔸).env Γ) {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ (model 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  SSA.V029ee33c.SC.Std.CEq.out_ctx_std_seg hA1 hEE hA1' hEE' hDet
    (fun _ => SSA.V7f394f5c.SC.Std.unif_std_seg) h hC γ hp hj

theorem CEq.poolEqAtS_std_of_thr {R : Bool → CRule → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hDet : R true .det → (RunOrder.SC.Std.poolEq 𝔸).DetSound (effSem 𝔸))
    (hThr : Vff77e904.Ref.PoolThreadLaws (thr 𝔸) (effSem 𝔸) (eff 𝔸)) {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg true L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ Designated.SC.PoolEqAt r r' P :=
  SSA.V029ee33c.SC.Std.CEq.poolEqAtS_std_of_thr hA1 hEE hDet
    (fun _ => SSA.V7f394f5c.SC.Std.unif_std_seg) hThr h

theorem CEq.poolEqAtS_std_seg {R : Bool → CRule → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hDet : R true .det → (RunOrder.SC.Std.poolEq 𝔸).DetSound (effSem 𝔸))
    {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ k}
    {r r' : CTm (thr 𝔸) Γ ξ k .reg}
    {P : CAssn (thr 𝔸) Γ} (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg true L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ Designated.SC.PoolEqAt r r' P :=
  SSA.V029ee33c.SC.Std.CEq.poolEqAtS_std_seg hA1 hEE hDet (fun _ => SSA.V7f394f5c.SC.Std.unif_std_seg) h

theorem CEq.poolEqAt_std_seg {R : Bool → CRule → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hDet : R true .det → (RunOrder.SC.Std.poolEq 𝔸).DetSound (effSem 𝔸))
    {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ k}
    {r r' : CTm (thr 𝔸) Γ ξ k .reg}
    {P : CAssn (thr 𝔸) Γ} (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg true L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ Designated.SC.PoolEqAtR r r' P :=
  SSA.V029ee33c.SC.Std.CEq.poolEqAt_std_seg hA1 hEE hDet (fun _ => SSA.V7f394f5c.SC.Std.unif_std_seg) h

theorem CEq.sound_std_of_thr {R : Bool → CRule → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hDet : R true .det → (RunOrder.SC.Std.poolEq 𝔸).DetSound (effSem 𝔸))
    (hThr : Vff77e904.Ref.PoolThreadLaws (thr 𝔸) (effSem 𝔸) (eff 𝔸)) {j : CEqJ (thr 𝔸)}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (Vff77e904.Ref.CEqJ.judg true j)) :
    j.Holds (RunOrder.SC.Std.poolEq 𝔸) :=
  SSA.V029ee33c.SC.Std.CEq.sound_std_of_thr hA1 hEE hDet (fun _ => SSA.V7f394f5c.SC.Std.unif_std_seg) hThr h

theorem CEq.sound_std_seg {R : Bool → CRule → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hDet : R true .det → (RunOrder.SC.Std.poolEq 𝔸).DetSound (effSem 𝔸))
    {j : CEqJ (thr 𝔸)} (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (Vff77e904.Ref.CEqJ.judg true j)) :
    j.Holds (RunOrder.SC.Std.poolEq 𝔸) :=
  SSA.V029ee33c.SC.Std.CEq.sound_std_seg hA1 hEE hDet (fun _ => SSA.V7f394f5c.SC.Std.unif_std_seg) h

end SSA.V7f394f5c.SC.Std

namespace SSA.V7f394f5c.SC.Std

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Designated.SC.Std hiding eff
open Vff77e904.SC.Std (eff)
open V029ee33c.Ref
open SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Γ' : Ctx sigD16} {ξ' : Comp Γ'} {l' : sigD16.LTy} {L' : LTyR (thr 𝔸).parts Γ' l'}
  {r r' : CTm (thr 𝔸) Γ' ξ' l' .reg} {P' : CAssn (thr 𝔸) Γ'}

theorem CEq.out_ctx_std_of_thr_seg {R R' : Bool → CRule → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab) (hA1' : ∀ b, ¬ R' b .acquire1)
    (hEE' : ¬ R' true .eqEffectReg ∧ ¬ R' true .eqEffectLab)
    (hDet : R true .det → (RunOrder.SC.Std.poolEq 𝔸).DetSound (effSem 𝔸))
    (hThr : Vff77e904.Ref.PoolThreadLaws (thr 𝔸) (effSem 𝔸) (eff 𝔸))
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg true L' r r' P'))
    {Γ : Ctx sigD16} {ξ : Comp Γ} {l : sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ l}
    {C : CCtx (thr 𝔸) Γ' ξ' l' Γ ξ l .reg} {P : CAssn (thr 𝔸) Γ}
    (hC : V029ee33c.Ref.CCtxDer (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R' L' P' (.reg L C P))
    (γ : (model 𝔸).env Γ) {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ (model 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  SSA.V029ee33c.SC.Std.CEq.out_ctx_std_of_thr_seg hA1 hEE hA1' hEE' hDet
    (fun _ => SSA.V7f394f5c.SC.Std.unif_std_seg) hThr h hC γ hp hj

end SSA.V7f394f5c.SC.Std

namespace SSA.V7f394f5c.SC.Std

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Designated.SC.Std hiding eff
open Vff77e904.SC.Std (eff)
open V029ee33c.Ref
open SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
  {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}

theorem CEq.unit_iff_std {R : Bool → CRule → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hDet : R true .det → (RunOrder.SC.Std.poolEq 𝔸).DetSound (effSem 𝔸))
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg true L r r' P)) (π : Pred) :
    CUnitReg π r P ↔ CUnitReg π r' P :=
  SSA.V029ee33c.SC.Std.CEq.unit_iff_std hA1 hEE hDet (fun _ => SSA.V7f394f5c.SC.Std.unif_std_seg) h π

end SSA.V7f394f5c.SC.Std

namespace SSA.V7f394f5c.SC.Std

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Designated.SC.Std hiding eff
open Vff77e904.SC.Std (eff)
open V029ee33c.Ref
open SSA.Std (sigD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
  {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}

variable {R : Bool → CRule → Prop}

theorem CLe.poolLeAtS_std (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hDet : R true .det → (RunOrder.SC.Std.poolEq 𝔸).DetSound (effSem 𝔸))
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (Vff77e904.Ref.CJudg.le true L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ Designated.SC.PoolLeAt r r' P :=
  SSA.V029ee33c.SC.Std.CLe.poolLeAtS_std hA1 hEE hDet (fun _ => SSA.V7f394f5c.SC.Std.unif_std_seg) h

theorem CLe.poolLeAt_std (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hDet : R true .det → (RunOrder.SC.Std.poolEq 𝔸).DetSound (effSem 𝔸))
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (Vff77e904.Ref.CJudg.le true L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ Designated.SC.PoolLeAtR r r' P :=
  SSA.V029ee33c.SC.Std.CLe.poolLeAt_std hA1 hEE hDet (fun _ => SSA.V7f394f5c.SC.Std.unif_std_seg) h

end SSA.V7f394f5c.SC.Std
