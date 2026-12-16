module

public import Silmaril.SSA.BaseStructure.Thms

/-!
# Fragments of the base judgment on the standard heap

Extends Neel Krishnaswami's *ssa-v2*, §§1.3–1.8 of `notes/lab-assertions-theory.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-base-structure.md`.
-/

@[expose] public section

namespace SSA.BaseStructure.Standard

/-- The sole rule exclusion. Both effect changes and one-name replacement remain available. -/
def NoInv (c : Rule) : Prop := c ≠ .roInv

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx Std.sig} {A : Std.sig.Ty}

/-- The exit in the total premise of Krishnaswami's one-name replacement rule.
The witness must avoid the environment, but may occur in the result. -/
noncomputable def freshExit (Q : Assn (Std.model 𝔸) (A :: .base .loc :: Γ)) :
    Assn (Std.model 𝔸) (A :: Γ) := ((Q.ren Ren.swap).and Assn.fresh₂).ex

/-- A producer returning through a single exit. Bounded deterministic heap blocks
may allocate any number of times along a branch. -/
inductive Producer (A : Std.sig.Ty) : {Γ : Ctx Std.sig} →
    RTm (Std.model 𝔸) Γ (.arr A) .reg → Prop
  | block {Γ d n c} : HeapTypicality.Block (Γ := Γ) A d n c → Producer A c

/-- Right side of one-name replacement, with the actual continuation. -/
noncomputable def statement {l : Std.sig.LTy} (P : Assn (Std.model 𝔸) Γ)
    (Q : Assn (Std.model 𝔸) (A :: .base .loc :: Γ)) (r : RTm (Std.model 𝔸) (A :: Γ) l .reg) :
    RTm (Std.model 𝔸) Γ l .reg :=
  .exhale .unit P.wk (.new (.inhale A (Q.ren Ren.wk.lift.lift)
    ((r.ren Ren.wk.lift).ren Ren.wk.lift)))

/-- All base rules with a restriction solely on the code certified by a replacement.
The certificate itself can use the full base system. -/
inductive WithProducers : Judg (Std.model 𝔸) (HeapTypicality.effects 𝔸) → Prop
  | infer {X : Judg (Std.model 𝔸) (HeapTypicality.effects 𝔸) → Prop} {c j} : c ≠ .replace →
      Step (Std.specs 𝔸) (HeapTypicality.effects 𝔸) X c j →
      (∀ i, X i → WithProducers i) → WithProducers j
  | replace {Γ : Ctx Std.sig} {l : Std.sig.LTy} {L : LTyR (Std.model 𝔸) Γ l}
      {A : Std.sig.Ty} {P F : Assn (Std.model 𝔸) Γ}
      {Q : Assn (Std.model 𝔸) (A :: .base .loc :: Γ)}
      {c : RTm (Std.model 𝔸) Γ (.arr A) .reg} {ε₀ ε ε' : Fx} (r : RTm (Std.model 𝔸) (A :: Γ) l .reg) :
      Producer A c →
      Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸) (.reg .tot (.arr A (freshExit Q) .one) c P ε₀) →
      ε₀.nb → HeapTypicality.Exact P → NoChoice Q →
      WithProducers (.reg .part L (.slet (.lam r) c) (P.star F) ε) →
      WithProducers (.reg .part L (statement P Q r) (P.star F) ε') →
      WithProducers (.eqReg L (.slet (.lam r) c) (statement P Q r) (P.star F))

end SSA.BaseStructure.Standard
