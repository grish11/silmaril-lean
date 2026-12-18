module

public import Silmaril.SSA.Krishnaswami7f394f5c.Std.UnifStdSeg.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.RA.Adequacy.Thms

/- Neel Krishnaswami · SSA-v2 · RA/Adequacy
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V7f394f5c.RAV

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC
open Designated.SC.Std (ax effSem model specs specs_valid thr)
open _root_.SSA.V029ee33c.Ref
open _root_.SSA.Designated.RAV _root_.SSA.RAV
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Rl : Bool → CRule → Prop}

theorem ctxEq_thr_std (hA1 : ∀ b, ¬ Rl b .acquire1)
    (hEE : ¬ Rl true .eqEffectReg ∧ ¬ Rl true .eqEffectLab)
    (hDet : Rl true .det → (RunOrder.SC.Std.poolEq 𝔸).DetSound (effSem 𝔸))
    {Γ : Ctx Std.sigD16} {ξ : Comp Γ} {l : Std.sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ l}
    {r r' : CTm (thr 𝔸) Γ ξ l .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) Rl (.eqReg true L r r' P)) :
    (overT 𝔸).CtxEq (thr 𝔸).sem (regTy L P) ∅ (regFill r) (regFill r') :=
  SSA.V029ee33c.RAV.ctxEq_thr_std hA1 hEE hDet (fun _ => SSA.V7f394f5c.SC.Std.unif_std_seg) h

end SSA.V7f394f5c.RAV
