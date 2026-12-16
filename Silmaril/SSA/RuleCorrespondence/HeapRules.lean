module

public import Silmaril.SSA.Krishnaswami.Std.AxAgree.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Sound.Thms

/-!
# Sequential heap equations

Neel Krishnaswami's *ssa-v2*, `notes/lab-assertions.md` §§4.7–4.8.
Adapted from his concurrent schemas in `lean/SSA/Std/AxAgree.lean`.
See `NOTICES/KrishnaswamiSSA`. This instance is for `Ref.RTm` on the
standard heap. The pinned `Std.specs` has an empty region-axiom field.
-/

@[expose] public section

namespace SSA.RuleCorrespondence

open Nom Ref SSA.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {k : sig.LTy}

/-- Heap schemas before substitution and framing. Both sides must separately
satisfy the ordinary partial typing at the chosen stoup. -/
inductive HeapRule (P : Assn (model 𝔸) Γ) :
    RTm (model 𝔸) Γ k .reg → RTm (model 𝔸) Γ k .reg → Prop
  | read (l : Tm sig .pure Γ (.base .loc)) (w : Tm sig .pure Γ (.base .val))
      (r : RTm (model 𝔸) (.base .val :: Γ) k .reg) :
      P.Entails ((pt l w).star .top) →
      HeapRule P (.op SEOp.read l r) (r.subst₁ w)
  | writeSame (l : Tm sig .pure Γ (.base .loc)) (w : Tm sig .pure Γ (.base .val))
      (r : RTm (model 𝔸) Γ k .reg) :
      P.Entails ((pt l w).star .top) →
      HeapRule P (.op SEOp.write (.pair l w) r.wk) r
  | writeWrite (l : Tm sig .pure Γ (.base .loc)) (w w' : Tm sig .pure Γ (.base .val))
      (r : RTm (model 𝔸) Γ k .reg) :
      HeapRule P (.op SEOp.write (.pair l w) (.op SEOp.write (.pair l.wk w'.wk) r.wk.wk))
        (.op SEOp.write (.pair l w') r.wk)
  | allocWrite (w w' : Tm sig .pure Γ (.base .val)) (r : RTm (model 𝔸) (.base .loc :: Γ) k .reg) :
      HeapRule P (.op SEOp.alloc w (.op SEOp.write (.pair (.var .z) w'.wk) r.wk))
        (.op SEOp.alloc w' r)
  | allocFree (w : Tm sig .pure Γ (.base .val)) (r : RTm (model 𝔸) Γ k .reg) :
      HeapRule P (.op SEOp.alloc w (.op SEOp.free (.var .z) r.wk.wk)) r
  | writeFree (l : Tm sig .pure Γ (.base .loc)) (w : Tm sig .pure Γ (.base .val))
      (r : RTm (model 𝔸) Γ k .reg) :
      HeapRule P (.op SEOp.write (.pair l w) (.op SEOp.free l.wk r.wk.wk)) (.op SEOp.free l r.wk)
  | commute (f g : SEOp) (v : Tm sig .pure Γ (sig.esrc f)) (u : Tm sig .pure Γ (sig.esrc g))
      (e : Tm sig .pure Γ ((specs 𝔸).sp f).G) (e' : Tm sig .pure Γ ((specs 𝔸).sp g).G)
      (r : RTm (model 𝔸) (sig.etrg g :: sig.etrg f :: Γ) k .reg) :
      P.Entails (((((specs 𝔸).sp f).preAt v e).star (((specs 𝔸).sp g).preAt u e')).star .top) →
      HeapRule P (.op f v (.op g u.wk r)) (.op g u (.op f v.wk (r.ren Ren.swap)))
  | allocNew (w : Tm sig .pure Γ (.base .val)) (r : RTm (model 𝔸) (.base .loc :: Γ) k .reg) :
      HeapRule P (.op SEOp.alloc w r) (.new (.inhale .unit (pt (.var .z) w.wk).wk r.wk))
  | freeExhale (l : Tm sig .pure Γ (.base .loc)) (r : RTm (model 𝔸) (.unit :: Γ) k .reg) :
      HeapRule P (.op SEOp.free l r) (.exhale .unit (ptAny l).wk r)
  | readObserve (l : Tm sig .pure Γ (.base .loc)) (r : RTm (model 𝔸) (.base .val :: Γ) k .reg) :
      HeapRule P (.op SEOp.read l r) (.observe (.base .val) (pt l.wk (.var .z)) r)
  | writeHavoc (l : Tm sig .pure Γ (.base .loc)) (w : Tm sig .pure Γ (.base .val))
      (r : RTm (model 𝔸) Γ k .reg) :
      HeapRule P (.op SEOp.write (.pair l w) (RTm.havoc (ptAny l.wk) r.wk)) (RTm.havoc (ptAny l) r)
  | havocFree (l : Tm sig .pure Γ (.base .loc)) (r : RTm (model 𝔸) Γ k .reg) :
      HeapRule P (RTm.havoc (ptAny l) (.op SEOp.free l r.wk)) (.op SEOp.free l r.wk)
  | writeRefill (l : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val))
      (r : RTm (model 𝔸) Γ k .reg) :
      HeapRule P (.op SEOp.write (.pair l v) r.wk)
        (.exhale .unit (ptAny l).wk (.inhale .unit (pt l v).wk.wk r.wk.wk))
  | havocWrite (l : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val))
      (r : RTm (model 𝔸) Γ k .reg) :
      HeapRule P (RTm.havoc (ptAny l) (.op SEOp.write (.pair l v) r.wk))
        (.op SEOp.write (.pair l v) r.wk)

/-- Only the equations change. No changes to instructions or their specifications. -/
def baseSpecs (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] : Specs (model 𝔸) :=
  { specs 𝔸 with ax := fun L r s P => HeapRule P r s ∧ TypReg L r P ∧ TypReg L s P }

end SSA.RuleCorrespondence
