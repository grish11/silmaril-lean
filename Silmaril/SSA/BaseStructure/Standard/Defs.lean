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

end SSA.BaseStructure.Standard
