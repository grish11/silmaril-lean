module

public import Silmaril.SSA.RuleCorrespondence.Derived
public import Silmaril.SSA.RuleCorrespondence.Reset
import Silmaril.Proofs.SSA.RuleCorrespondence.Recovery

/-!
# Recovering heap rules from the ghost equations

New derivations of Neel Krishnaswami's *ssa-v2*, theory §1.9.
See `NOTICES/KrishnaswamiSSA`. These proofs do not invoke the
direct read, same-value write or allocation/free schema.
-/

public section

namespace SSA.RuleCorrespondence

open Nom SepAlg Ref SSA.Std BaseStructure

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {k : sig.LTy}
  {E : EffAlg (model 𝔸)} {L : LTyR (model 𝔸) Γ k} {P F : Assn (model 𝔸) Γ}
  {a b c : E.E Γ} {l : Tm sig .pure Γ (.base SBase.loc)} {v : Tm sig .pure Γ (.base .val)}
  {r : RTm (model 𝔸) Γ k .reg}

/-- Recover read from read/observe and the functional observation rule. -/
theorem read_via_observe {t : RTm (model 𝔸) (.base .val :: Γ) k .reg}
    (owned : P.Entails ((pt l v).star .top))
    (hd : Der (baseSpecs 𝔸) E (.reg .part L (.op SEOp.read l t) P a))
    (ho : Der (baseSpecs 𝔸) E (.reg .part L (.observe (.base .val) (pt l.wk (.var .z)) t) P b))
    (hc : Der (baseSpecs 𝔸) E (.reg .part L (t.subst₁ v) P c)) :
    Der (baseSpecs 𝔸) E (.eqReg L (.op SEOp.read l t) (t.subst₁ v) P) :=
  Proofs.read_via_observe owned hd ho hc

/-- Recover a same-value write on a known cell and arbitrary frame.
Refill with the specified value, then cancel a strictly exact havoc. -/
theorem same_via_refill (g : EffectSubst E)
    (hr : Der (baseSpecs 𝔸) E (.reg .part L r ((pt l v).star F) c)) :
    Der (baseSpecs 𝔸) E (.eqReg L (.op SEOp.write (.pair l v) r.wk) r ((pt l v).star F)) :=
  Proofs.same_via_refill g hr

/-- Allocation followed by freeing the result, derived using only
allocation/new and free/exhale. The extra location-context typing
avoids unrestricted weakening through replacement. -/
theorem alloc_free_via_new (g : EffectSubst E) (v : Tm sig .pure Γ (.base .val))
    (h : Der (baseSpecs 𝔸) E (.reg .part L r F a))
    (hw : Der (baseSpecs 𝔸) E (.reg .part (L.wk (A := .base SBase.loc)) r.wk F.wk (E.wk a))) :
    Der (baseSpecs 𝔸) E (.eqReg L (.op SEOp.alloc v (.op SEOp.free (.var .z) r.wk.wk)) r F) :=
  Proofs.alloc_free_via_new g v h hw

/-- A single continuation typing at the read contract suffices. The
substituted branch, observation and original read are all derived. -/
theorem read_from_post (g : EffectSubst E) {t : RTm (model 𝔸) (.base .val :: Γ) k .reg}
    (h : Der (baseSpecs 𝔸) E (.reg .part L.wk t
      ((((specs 𝔸).sp SEOp.read).postAt l v).star F.wk) (E.wk a))) :
    Der (baseSpecs 𝔸) E (.eqReg L (.op SEOp.read l t) (t.subst₁ v) ((pt l v).star F)) :=
  Proofs.read_from_post g h

/-- The dead store equation at a jump holds up to the stoup which
forgets the contents of the cell. No typing of a body is assumed. -/
theorem dead_store_jump {A : sig.Ty} {U : Assn (model 𝔸) (A :: Γ)} (g : EffectSubst E)
    (l : Tm sig .pure Γ (.base SBase.loc)) (w : Tm sig .pure Γ (.base .val)) (x : Tm sig .pure Γ A) :
    let B := ptAny (𝔸 := 𝔸) l
    let jump := RTm.app (Silmaril.SSA.FixIgnores.entry B.wk) x
    Der (baseSpecs 𝔸) E (.eqReg (Silmaril.SSA.FixIgnores.inv U B.wk)
      (.op SEOp.write (.pair l w) jump.wk) jump ((U.subst x).star B)) :=
  Proofs.dead_store_jump g l w x

end SSA.RuleCorrespondence
