module

public import Silmaril.SSA.Krishnaswami7f394f5c.Std.UnifStd.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.RA.SafetyRunsTotCl.Thms

/- Neel Krishnaswami · SSA-v2 · RA/SafetyRunsTotCl
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V7f394f5c.RAV

open Designated.SC.Std (poolEqRuns thr specs specs_valid ax)
open Vff77e904.SC.Std (eff)
open SSA.RAV (overT)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem sound_ra_std {Rl : Bool → V029ee33c.Ref.CRule → Prop}
    {j : Vff77e904.Ref.CJudg (thr 𝔸) (eff 𝔸)}
    (h : V029ee33c.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) Rl j) :
    j.SemIn (V029ee33c.Ref.raRunsTotClSafety (overT 𝔸) specs_valid) fun _ => poolEqRuns 𝔸 :=
  SSA.V029ee33c.RAV.sound_ra_std (fun _ _ => SSA.V7f394f5c.SC.Std.unif_std) h

end SSA.V7f394f5c.RAV
