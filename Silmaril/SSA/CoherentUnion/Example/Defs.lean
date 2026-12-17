module

public import Silmaril.SSA.UniformTotal.Defs
public import Silmaril.SSA.KrishnaswamiDesignations.Std.UnitPred.Defs
public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuckLaw.Defs

/-! Independent Silmaril proofs for **Neel Krishnaswami**'s *ssa-v2*,
`notes/concurrent/total-runs.md` §4 (O1)(c) at
`95e9c8ce9ffb4a0ef2b90529e09df2e79f50fad2`.
See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section

namespace SSA.Pool.CoherentUnion.Example

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg TotalBounds
open scoped Pointwise ProdAlg

noncomputable section

abbrev T := thr ℕ
abbrev K : SSA.Std.sigD16.LTy := .arr .unit
abbrev R : T.Fml := ⟨.emp, 0⟩

/-- The one subject in Krishnaswami's proposed test of amalgamation. -/
def cycle (ℓ : ℕ) : T.Tr ((model ℕ).lab K) :=
  acquireN ℓ (releaseN ℓ (Tree.ret ()))

/-- The entire free lock, with no level below the ceiling. -/
def whole (ℓ : ℕ) : LPart ℕ (Heap ℕ) T.Fml :=
  (cell (Heap ℕ) ℓ (LCell.full false R), .obs 0 ∅)

/-- The free half of the same lock. Level zero is below this ceiling. -/
def share (ℓ : ℕ) : LPart ℕ (Heap ℕ) T.Fml :=
  (cell (Heap ℕ) ℓ (halfCell false R), .obs 1 ∅)

/-- The common return assertion permits exactly the two original holdings. -/
def post (ℓ : ℕ) : PostL T K := fun _ => {whole ℓ} ∪ {share ℓ}

end
end SSA.Pool.CoherentUnion.Example
