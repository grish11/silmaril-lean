module

public import Silmaril.SSA.Krishnaswami7f394f5c.Std.UnifStd.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Std.EffOrderForkRuns.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Std/EffOrderForkRuns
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

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
  {L : LTyR (thr 𝔸).parts Γ k}

theorem effR_forkJoin_of_der_runs_lvl {R : Bool → CRule → Prop}
    (hDet : ∀ b, R b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (poolEqRuns 𝔸))
    (hRT : ¬ R false .roInvTot)
    {P₀ : CAssn (thr 𝔸) Γ}
    (P Q : FmlIn (thr 𝔸) Γ) (c : CTm (thr 𝔸) Γ ξ (.arr .unit) .reg) (r : CTm (thr 𝔸) Γ ξ k .reg)
    {ε ε' : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R
      (.reg .part L (.fork P Q c (.join (.var .z) r.wk)) P₀ ε))
    (h' : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.reg .part L (.slet (.lam r.wk) c) P₀ ε')) :
    V4b3f8f5b.SC.CEffRegR L (.fork P Q c (.join (.var .z) r.wk)) P₀ ((eff 𝔸).fx ε') :=
  SSA.V8d3c3398.SC.Std.effR_forkJoin_of_der_runs_lvl hDet
    (fun _ _ => SSA.V7f394f5c.SC.Std.unif_std) hRT P Q c r h h'

end SSA.V7f394f5c.SC.Std
