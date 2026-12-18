module

public import Silmaril.SSA.Krishnaswami7f394f5c.Std.UnifStd.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Std.TotCl.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Std/TotCl
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V7f394f5c.SC.Std

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Designated.SC.Std hiding eff
open Vff77e904.SC.Std (eff)
open V029ee33c.Ref
open SSA.Std (sigD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {R : Bool → CRule → Prop}

theorem CDerOn.regT_std {Γ : Ctx sigD16} {ξ : Comp Γ} {l : sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ l} {r : CTm (thr 𝔸) Γ ξ l .reg} {P : CAssn (thr 𝔸) Γ}
    {ε : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.reg .tot L r P ε)) :
    (V5f8fd950.Ref.scTotCl (thr 𝔸)).ValidReg L r P ∧ V4b3f8f5b.SC.CEffRegR L r P ((eff 𝔸).fx ε) :=
  SSA.V029ee33c.SC.Std.CDerOn.regT_std (fun _ _ => SSA.V7f394f5c.SC.Std.unif_std) h

theorem CDerOn.reg_std {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    {ε : (eff 𝔸).E Γ} (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.reg .part L r P ε)) :
    (scRuns (thr 𝔸)).ValidReg L r P ∧ V4b3f8f5b.SC.CEffRegR L r P ((eff 𝔸).fx ε) :=
  SSA.V029ee33c.SC.Std.CDerOn.reg_std (fun _ _ => SSA.V7f394f5c.SC.Std.unif_std) h

theorem CDerOn.sound_std {j : CJudg (thr 𝔸) (eff 𝔸)}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R j) : V933cfb5a.Ref.CJudg.Sem (fun _ => poolEqRuns 𝔸) j :=
  SSA.V029ee33c.SC.Std.CDerOn.sound_std (fun _ _ => SSA.V7f394f5c.SC.Std.unif_std) h

theorem CDerOn.totCl_std {Γ : Ctx sigD16} {ξ : Comp Γ} {l : sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ l} {r : CTm (thr 𝔸) Γ ξ l .reg} {P : CAssn (thr 𝔸) Γ}
    {ε : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.reg .tot L r P ε)) :
    (V5f8fd950.Ref.scTotCl (thr 𝔸)).ValidReg L r P :=
  SSA.V029ee33c.SC.Std.CDerOn.totCl_std (fun _ _ => SSA.V7f394f5c.SC.Std.unif_std) h

theorem CDerOn.totCl_std_lab {Γ : Ctx sigD16} {ξ : Comp Γ} {l k : sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ l} {t : CTm (thr 𝔸) Γ ξ l (.lab k)}
    {M : LTyR (thr 𝔸).parts Γ k}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.lab .tot L t M)) :
    (V5f8fd950.Ref.scTotCl (thr 𝔸)).ValidLab L t M :=
  SSA.V029ee33c.SC.Std.CDerOn.totCl_std_lab (fun _ _ => SSA.V7f394f5c.SC.Std.unif_std) h

theorem CEq.sound_std {b : Bool} {j : CEqJ (thr 𝔸)}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (Vff77e904.Ref.CEqJ.judg b j)) : j.HoldsRuns (poolEqRuns 𝔸) :=
  SSA.V029ee33c.SC.Std.CEq.sound_std (fun _ _ => SSA.V7f394f5c.SC.Std.unif_std) h

end SSA.V7f394f5c.SC.Std
