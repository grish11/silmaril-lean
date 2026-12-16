module

public import Silmaril.SSA.ResetReflection.Exit.Thms

/-! Public clients of the definedness theorem and the original proof rules.
All three use the standard model of Neel Krishnaswami's λ_lab. -/

public section

namespace SSA.ResetReflection.Examples

open Ref SSA.Std Silmaril.SSA.FixIgnores HeapExample ResetSimulation.Spin

-- Any round at the cell invariant, with only the original loop typing.
example {t : RTm (model ℕ) ctx (.prod label label) (.lab label)}
    {L : LTyR (model ℕ) ctx label} {s : RTm (model ℕ) ctx label (.lab label)}
    (e : Der (Std.specs ℕ) (HeapTypicality.effects ℕ)
      (.eqLab (.prod invariant invariant) (onBack owns t) (hv owns (onBack owns t)) invariant))
    (d : Der (Std.specs ℕ) (HeapTypicality.effects ℕ) (.lab .part L (.fix s t) invariant)) :
    EqLab L (.fix s t) (hv owns (.fix s t)) invariant :=
  of_der equivariant noInvent Heap.w1 w2 precise specs_valid (fun _ _ _ _ h => h.elim) e d

-- Same terms and types as the silent cycle of #12535. The signature has no region equations.
example : Der (Std.specs ℕ) (HeapTypicality.effects ℕ)
    (.eqLab invariant (.fix .stoup repeatRound) (hv owns (.fix .stoup repeatRound)) invariant) :=
  silent_stoup (BaseStructure.heapSubst ℕ) precise

-- Outcome agreement by itself cannot replace semantic definedness.
example : AgreeLab (.fix .stoup body) (hv owns (.fix .stoup body)) (invariant (𝔸 := ℕ)) ∧
    ¬ EqLab (Exit.emptyExit (N := ℕ)) (.fix .stoup body) (hv owns (.fix .stoup body)) invariant :=
  ⟨HeapExample.equation.2.2, fun h => Exit.neither_endpoint.1 h.1.typ⟩

end SSA.ResetReflection.Examples
