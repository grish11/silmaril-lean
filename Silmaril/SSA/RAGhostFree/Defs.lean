module

public import Silmaril.SSA.KrishnaswamiRoTot.RA.EraseTyped.Thms

/-!
# Closed non-atomic RA programs in Neel Krishnaswami's *ssa-v2*

Names for the two initial pools and the admissible heaps.
See the [guide](../../../docs/ssa/ssa-v2/comparisons/ra-ghost-free.md).
-/

@[expose] public section
noncomputable section

namespace SSA.RAGhostFree

open Designated Designated.Ref Designated.SC
open Designated.SC.Std (model thr)
open Nom SepAlg
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {A : Std.sigD16.Ty}

/-- Start with no thread or lock tokens and the full obligation at infinity. -/
def entries (P : CAssn (thr N) []) : Set (Heap N) :=
  {w | (((w, emp), Obs.obs ⊤ ∅) : LPart N (Heap N) (thr N).Fml) ∈ P.sat PUnit.unit}

/-- Forget the formulas. Ghost nodes can still be present. -/
abbrev source (r : CTm (thr N) [] .nil (.arr A) .reg) :=
  St.init (Tree.forget (r.den (PUnit.unit : (model N).env [])))

/-- Erase ghost code and interpret the computational syntax on base actions. -/
abbrev target (r : CTm (thr N) [] .nil (.arr A) .reg) :=
  St.init (r.erased.den₀ (thr N) ((model N).cenv .nil (PUnit.unit : (model N).env [])))

end SSA.RAGhostFree
