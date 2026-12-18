module

public import Silmaril.SSA.Krishnaswami7f394f5c.Std.UnifStd.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Std.TotBelow.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Std/TotBelow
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
  (hRT : ¬ R false .roInvTot)

include hRT

theorem CDerOn.sound_std_totBelow {Γ : Ctx sigD16} {ξ : Comp Γ} {l : sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ l} {r : CTm (thr 𝔸) Γ ξ l .reg} {P : CAssn (thr 𝔸) Γ}
    {ε : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.reg .tot L r P ε)) :
    (SSA.Ref.scTotBelow (thr 𝔸)).ValidReg L r P :=
  SSA.V029ee33c.SC.Std.CDerOn.sound_std_totBelow (fun _ _ => SSA.V7f394f5c.SC.Std.unif_std) hRT h

theorem CDerOn.sound_std_totBelow_lab {Γ : Ctx sigD16} {ξ : Comp Γ} {l k : sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ l} {t : CTm (thr 𝔸) Γ ξ l (.lab k)}
    {M : LTyR (thr 𝔸).parts Γ k}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.lab .tot L t M)) :
    (SSA.Ref.scTotBelow (thr 𝔸)).ValidLab L t M :=
  SSA.V029ee33c.SC.Std.CDerOn.sound_std_totBelow_lab (fun _ _ => SSA.V7f394f5c.SC.Std.unif_std) hRT h

end SSA.V7f394f5c.SC.Std
