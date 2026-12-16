module

public import Silmaril.SSA.ContextsComparison.ActionRules.Defs
public import Silmaril.SSA.ContextsComparison.Motion.Thms
public import Silmaril.SSA.ContextsComparison.Thms
public import Silmaril.SSA.SeparationComparison.Havoc.Thms
public import Silmaril.SSA.Krishnaswami.Std.MetaAx.Thms
import Silmaril.Proofs.SSA.ContextsComparison.ActionRules.Sound
import Silmaril.Proofs.SSA.ContextsComparison.ActionRules.Closure
import Silmaril.Proofs.SSA.ContextsComparison.ActionRules.Derive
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

/-- Open-pool equality and validity of both regions. -/
theorem region {b : Bool} (h : CDer (specs 𝔸) (eff 𝔸) (Laws 𝔸) (.eqReg b L s t P)) :
    CValidReg L s P ∧ CValidReg L t P ∧ PoolEqAt s t P :=
  (ceqReg_pool_iff equivariant noInvent Heap.w1 localAct).mp (sound h)

/-- T3 at either flag for the original semantic programs with holes. -/
theorem ctxEq {b : Bool} (h : CDer (specs 𝔸) (eff 𝔸) (Laws 𝔸) (.eqReg b L s t P)) :
    Pool.Fill.CtxEq (model 𝔸).Mt (thr 𝔸).sem (regTy L P) ∅ (regFill s) (regFill t) :=
  CEqReg.ctxEq equivariant noInvent Heap.w1 localAct (sound h)

/-- Typed contexts may themselves use the new laws. Apply
`ContextsComparison.out_of_covers` to `sound h` and `covers hc`. -/
theorem covers {R : CRule → Prop} {J : CCtxJ (thr 𝔸) Γ k}
    (hc : CCtxDer (specs 𝔸) (eff 𝔸) (Laws 𝔸) R L P J) : ContextHoles.Covers L P id J :=
  ContextHoles.covers equivariant noInvent Heap.w1 localAct specs_valid
    (fun _ h => (sound h.toCDer).valid.1) hc

section Derivations

local notation "T" => thr 𝔸
local notation "spec" => Specs.sp (specs 𝔸)
local notation "Der" => CDer (specs 𝔸) (eff 𝔸) (Laws 𝔸)

variable {Q : Assn (model 𝔸) Γ} {F : CAssn (thr 𝔸) Γ} {f : SEOp}
  (v : Tm sig .pure Γ (sig.esrc f)) (e : Tm sig .pure Γ ((specs 𝔸).sp f).G)
  {r : CTm (thr 𝔸) (sig.etrg f :: Γ) k .reg} {ε : (eff 𝔸).E (sig.etrg f :: Γ)} {b : Bool}

variable (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
include hd

/-- Exchange using only a partial suffix typing on the returned state,
the havoc footprint and any unused frame. -/
theorem exchange (nf : f ≠ SEOp.free)
    (h : Der (.reg .part L.wk r ((liftA T Q.wk).star ((liftA T ((spec f).postAt v e)).star F.wk)) ε)) :
    Der (.eqReg b L (CTm.havoc Q (.op f v r)) (.op f v (CTm.havoc Q.wk r))
      ((liftA T Q).star ((liftA T ((spec f).preAt v e)).star F))) :=
  Proofs.exchange v e hd nf h

/-- Repeated havoc absorbs across every standard primitive, including free. -/
theorem absorb
    (h : Der (.reg .part L.wk r ((liftA T Q.wk).star ((liftA T ((spec f).postAt v e)).star F.wk)) ε)) :
    Der (.eqReg b L (CTm.havoc Q (.op f v (CTm.havoc Q.wk r))) (.op f v (CTm.havoc Q.wk r))
      ((liftA T Q).star ((liftA T ((spec f).preAt v e)).star F))) :=
  Proofs.absorb v e hd h

/-- §4.11. If the suffix ignores Q at the operation postcondition,
so does the prefixed region at the precondition. This works even for free. -/
theorem ignores_op
    (h : Der (.reg .part L.wk r ((liftA T Q.wk).star ((liftA T ((spec f).postAt v e)).star F.wk)) ε))
    (ig : Der (.eqReg b L.wk r (CTm.havoc Q.wk r)
      ((liftA T Q.wk).star ((liftA T ((spec f).postAt v e)).star F.wk)))) :
    Der (.eqReg b L (.op f v r) (CTm.havoc Q (.op f v r))
      ((liftA T Q).star ((liftA T ((spec f).preAt v e)).star F))) :=
  Proofs.ignores_op v e hd h ig

end Derivations

end SSA.ContextsComparison.ActionRules
