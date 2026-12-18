module

public import Silmaril.SSA.Krishnaswami7f394f5c.Std.UnifStd.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Std.DetOrder.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Std/DetOrder
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V7f394f5c.SC.Std

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Designated.SC.Std hiding eff
open Vff77e904.SC.Std (eff)
open V029ee33c.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem CDerOn.sound_std_ofLaws_ofConv_lvl {R : Bool → CRule → Prop}
    (hC : V4b3f8f5b.SC.Pool.DetConv (model 𝔸).Mt (thr 𝔸).sem)
    (hLaw : ∀ b, R b .law → Vff77e904.SC.EqSemRuns.SatOrder (poolEqRuns 𝔸) (eff 𝔸) (ax 𝔸) b)
    (hRT : ¬ R false .roInvTot)
    {j : CJudg (thr 𝔸) (eff 𝔸)} (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R j) :
    TotalMode.Ref.CJudg.SemLvl (fun _ => poolEqRuns 𝔸) j :=
  SSA.V029ee33c.SC.Std.CDerOn.sound_std_ofLaws_ofConv_lvl hC hLaw
    (fun _ _ => SSA.V7f394f5c.SC.Std.unif_std) hRT h

end SSA.V7f394f5c.SC.Std
