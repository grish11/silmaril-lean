module

public import Silmaril.SSA.MorphismCompleteness.Allocation
public import Silmaril.SSA.MorphismCompleteness.Interleaved
public import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Part1.Thms

import Silmaril.Proofs.SSA.MorphismCompleteness.Universality

/-!
# A failure of C1 for every class containing the standard heap

New proofs for Neel Krishnaswami's *ssa-v2*. See `NOTICES/KrishnaswamiSSA`
and `docs/projects/compilers/ssa-morphism-models.md` for the exact hypotheses.
-/

public section
noncomputable section

namespace Silmaril.SSA.MorphismCompleteness.Allocation

open _root_.SSA Ref Nom SepAlg Std AllocationFreshness
open AssertionCompleteness (realize)

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {I : Model N sig W} {Γ : Ctx sig}

/-- An equivariant relation cannot single out a name outside the support
of all its parameters. Here those parameters are a location and a state. -/
theorem fresh_remainder (A : World) (γ : A.interp.model.env Γ)
    (x : A.interp.model.ty Loc) (g : A.interp.State)
    (h : Disjoint (supp (𝔸 := A.interp.Names) x) (supp g)) :
    g ∈ (remainder A.cells).sat (γ, x) :=
  Proofs.fresh_remainder A γ x g h

/-- Universal framed validity. Pure constructors, actions, heaps and
points-to can vary. This uses only the displayed properties of `World`. -/
theorem valid (A : World) :
    EqReg (.arr Loc (post A.cells) .one) (realize A.interp.model (direct (Γ := Γ)))
      (realize A.interp.model indirect) .top :=
  Proofs.valid A

end Silmaril.SSA.MorphismCompleteness.Allocation
