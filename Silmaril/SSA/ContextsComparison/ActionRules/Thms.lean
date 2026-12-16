module

public import Silmaril.SSA.ContextsComparison.ActionRules.Defs
public import Silmaril.SSA.ContextsComparison.Motion.Thms
public import Silmaril.SSA.OuterSoundness.Sound
public import Silmaril.SSA.SeparationComparison.Havoc.Thms
public import Silmaril.SSA.Krishnaswami.Std.MetaAx.Thms
import Silmaril.Proofs.SSA.ContextsComparison.ActionRules.Sound
import Silmaril.Proofs.SSA.ContextsComparison.ActionRules.Closure
import Silmaril.Proofs.SSA.ContextsComparison.ActionRules.Room

/-! # Inclusion and soundness for the extended signature -/

public section

namespace SSA.ContextsComparison.ActionRules

open Nom Ref SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

section Inclusion

variable {S : Sig} {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 S W} {T : ThrModel I}
  {Sg : Specs I} {𝓔 : CEffAlg T} {X Y : CAx T}
  (inc : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {s t : CTm T Γ l .reg}
    {P : CAssn T Γ}, X L s t P → Y L s t P)
include inc

/-- Enlarging the signature preserves all four derivation forms,
including typing premises hidden inside thread and effect laws. -/
theorem signature_mono {j : CJudg T 𝓔} (h : CDer Sg 𝓔 X j) : CDer Sg 𝓔 Y j :=
  Proofs.signature_mono inc h

end Inclusion

section Guard

variable {W : Type} {S : ActSig}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {a : S.Act}

/-- For a persistent primitive the two no-free conditions agree.
A framed step on a fault-free part projects to the empty frame. -/
theorem noFree_iff (hW : NomSepAlg.W1 𝔸 W) (ha : M.PersAct a) :
    Motion.NoFree M a ↔ SeparationComparison.NoRelease M a :=
  Proofs.noFree_iff hW ha

end Guard

open SSA.Std

variable {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k}
  {s t : CTm (thr 𝔸) Γ k .reg} {P : CAssn (thr 𝔸) Γ}
  {j : CJudg (thr 𝔸) (eff 𝔸)}

/-- Every pinned derivation embeds without changing its judgment. -/
theorem of_pinned (h : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) j) :
    CDer (specs 𝔸) (eff 𝔸) (Laws 𝔸) j :=
  signature_mono (fun a => .pinned a) h

/-- The guards persist when the exit and input are framed together. -/
theorem frame_closed : CAx.FrameClosed (Laws 𝔸) :=
  Proofs.frame_closed

/-- Simultaneous value substitution transports the witness and all
footprint and specification premises. -/
theorem subst_closed : CAx.SubstClosed (Laws 𝔸) :=
  Proofs.subst_closed

/-- A primitive equation is validated at the inner equality. -/
theorem valid_law (h : Laws 𝔸 L s t P) (hs : CValidReg L s P) (ht : CValidReg L t P) :
    TEqAt L s t P :=
  Proofs.valid_law h hs ht

/-- All derivations, including uses below congruence and inner effect
transfer, satisfy the interpretation selected by the equation flag. -/
theorem mixed (h : CDer (specs 𝔸) (eff 𝔸) (Laws 𝔸) j) :
    j.Sem ((teqEq 𝔸).pick (poolEq 𝔸)) (effSem 𝔸) :=
  Proofs.mixed h

/-- At either flag, the same derivations interpret equations by
open-pool equality and typings by validity with effects. -/
theorem sound (h : CDer (specs 𝔸) (eff 𝔸) (Laws 𝔸) j) :
    j.Sem (fun _ => poolEq 𝔸) (effSem 𝔸) :=
  Proofs.sound h

end SSA.ContextsComparison.ActionRules
