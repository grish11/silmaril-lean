module

public import Silmaril.SSA.Krishnaswami7f394f5c.Std.UnifStd.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Std.SoundRunsOrderLaws.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Std/SoundRunsOrderLaws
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
  (hC : V4b3f8f5b.SC.Pool.DetConv (model 𝔸).Mt (thr 𝔸).sem)
  (hRT : ¬ R false .roInvTot)

include hC hRT

theorem CDerOn.sound_std_ofConv_lvl {j : CJudg (thr 𝔸) (eff 𝔸)}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R j) : TotalMode.Ref.CJudg.SemLvl (fun _ => poolEqRuns 𝔸) j :=
  SSA.V029ee33c.SC.Std.CDerOn.sound_std_ofConv_lvl hC (fun _ _ => SSA.V7f394f5c.SC.Std.unif_std) hRT h

theorem CEq.sound_std_ofConv_lvl {b : Bool} {j : CEqJ (thr 𝔸)}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (Vff77e904.Ref.CEqJ.judg b j)) : j.HoldsRuns (poolEqRuns 𝔸) :=
  SSA.V8d3c3398.SC.Std.CEq.sound_std_ofConv_lvl hC (fun _ _ => SSA.V7f394f5c.SC.Std.unif_std) hRT h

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

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {R : Bool → CRule → Prop}
  (hDet : ∀ b, R b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (poolEqRuns 𝔸))
  (hRT : ¬ R false .roInvTot)

include hDet hRT

theorem CDerOn.reg_std_ofDet_lvl {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    {ε : (eff 𝔸).E Γ} (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.reg .part L r P ε)) :
    (scRuns (thr 𝔸)).ValidReg L r P ∧ V4b3f8f5b.SC.CEffRegR L r P ((eff 𝔸).fx ε) :=
  SSA.V8d3c3398.SC.Std.CDerOn.reg_std_ofDet_lvl hDet (fun _ _ => SSA.V7f394f5c.SC.Std.unif_std) hRT h

theorem CDerOn.sound_std_ofDet_lvl {j : CJudg (thr 𝔸) (eff 𝔸)}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R j) : TotalMode.Ref.CJudg.SemLvl (fun _ => poolEqRuns 𝔸) j :=
  SSA.V029ee33c.SC.Std.CDerOn.sound_std_ofDet_lvl hDet (fun _ _ => SSA.V7f394f5c.SC.Std.unif_std) hRT h

theorem CEq.sound_std_ofDet_lvl {b : Bool} {j : CEqJ (thr 𝔸)}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (Vff77e904.Ref.CEqJ.judg b j)) : j.HoldsRuns (poolEqRuns 𝔸) :=
  SSA.V8d3c3398.SC.Std.CEq.sound_std_ofDet_lvl hDet (fun _ _ => SSA.V7f394f5c.SC.Std.unif_std) hRT h

end SSA.V7f394f5c.SC.Std
