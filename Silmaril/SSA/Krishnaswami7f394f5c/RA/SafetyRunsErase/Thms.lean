module

public import Silmaril.SSA.Krishnaswami7f394f5c.Std.UnifStd.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.RA.SafetyRunsErase.Thms

/- Neel Krishnaswami · SSA-v2 · RA/SafetyRunsErase
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V7f394f5c.RAV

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

end SSA.V7f394f5c.RAV
