module

public import Silmaril.SSA.BaseStructure.Thms

/-!
# Base derivations without read-only invariance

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

end SSA.BaseStructure.Standard
