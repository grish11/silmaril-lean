module

public import Silmaril.SSA.Krishnaswami7f394f5c.Std.UnifStd.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.RA.SafetyRunsErase.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.RA.SafetyRunsTotCl.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Std.DetConv.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Std.TotCl.Thms

/-!
# Run soundness from standard SC uniformity

This opt-in Silmaril companion applies Neel Krishnaswami's earlier
guarded results to his theorem at the standard SC model on runs.
Both flags are allowed. RA uses the SC equality through erasure.
The level reading still excludes the false-flag total read-only rule.
See the [guide](../../../docs/ssa/ssa-v2/krishnaswami-7f394f5c.md).
-/

public section

namespace SSA.RunSoundness.RAV

open Designated.SC.Std (poolEqRuns thr specs specs_valid ax)
open Vff77e904.SC.Std (eff)
open SSA.RAV (overT)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem sound_ra_std {Rl : Bool → V029ee33c.Ref.CRule → Prop}
    {j : Vff77e904.Ref.CJudg (thr 𝔸) (eff 𝔸)}
    (h : V029ee33c.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) Rl j) :
    j.SemIn (V029ee33c.Ref.raRunsTotClSafety (overT 𝔸) specs_valid) fun _ => poolEqRuns 𝔸 :=
  SSA.V029ee33c.RAV.sound_ra_std (fun _ _ => SSA.V7f394f5c.SC.Std.unif_std) h

end SSA.RunSoundness.RAV

namespace SSA.RunSoundness.RAV

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC
open Designated.SC.Std (thr specs specs_valid poolEqRuns ax model not_blocked)
open Vff77e904.SC.Std (eff)
open _root_.SSA.V029ee33c.Ref
open _root_.SSA.Designated.RAV _root_.SSA.RAV
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem sound_ra_std_lvl {Rl : Bool → CRule → Prop}
    (hRT : ¬ Rl false .roInvTot)
    {j : CJudg (thr 𝔸) (eff 𝔸)}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) Rl j) :
    j.SemIn (V63e9a0d7.Ref.raRunsSafety (overT 𝔸) specs_valid) fun _ => poolEqRuns 𝔸 :=
  SSA.V029ee33c.RAV.sound_ra_std_lvl (fun _ _ => SSA.V7f394f5c.SC.Std.unif_std) hRT h

end SSA.RunSoundness.RAV

namespace SSA.RunSoundness.SC.Std

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Designated.SC.Std hiding eff
open Vff77e904.SC.Std (eff)
open V029ee33c.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {R : Bool → CRule → Prop}
  (hRT : ¬ R false .roInvTot)

include hRT

theorem CDerOn.sound_std_lvl {j : CJudg (thr 𝔸) (eff 𝔸)}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R j) : TotalMode.Ref.CJudg.SemLvl (fun _ => poolEqRuns 𝔸) j :=
  SSA.V029ee33c.SC.Std.CDerOn.sound_std_lvl (fun _ _ => SSA.V7f394f5c.SC.Std.unif_std) hRT h

end SSA.RunSoundness.SC.Std

namespace SSA.RunSoundness.SC.Std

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

theorem CDerOn.sound_std {j : CJudg (thr 𝔸) (eff 𝔸)}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R j) : V933cfb5a.Ref.CJudg.Sem (fun _ => poolEqRuns 𝔸) j :=
  SSA.V029ee33c.SC.Std.CDerOn.sound_std (fun _ _ => SSA.V7f394f5c.SC.Std.unif_std) h

theorem CEq.sound_std {b : Bool} {j : CEqJ (thr 𝔸)}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (Vff77e904.Ref.CEqJ.judg b j)) : j.HoldsRuns (poolEqRuns 𝔸) :=
  SSA.V029ee33c.SC.Std.CEq.sound_std (fun _ _ => SSA.V7f394f5c.SC.Std.unif_std) h

end SSA.RunSoundness.SC.Std
