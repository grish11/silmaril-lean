module

import Silmaril.SSA.AddressSimulation.Thms

/-! Public client of the derivation of M9 for a loop with a location
parameter and no decreasing variant. See NOTICES/KrishnaswamiSSA. -/

namespace SSA.AddressSimulation.Client

open ResetSimulation Ref SSA.Std RuleCorrespondence Silmaril.SSA.FixIgnores

private abbrev loc : sig.Ty := .base .loc
private noncomputable abbrev cell : Assn (model ℕ) [loc] := ptAny (.var .z)
private noncomputable abbrev M := inv .emp cell
private noncomputable abbrev loop : RTm (model ℕ) [] (.arr loc) (.lab (.arr loc)) :=
  .fix .stoup (.snd .stoup)

-- An actual proof in the base calculus, using the validated heap schemas.
private theorem reset : Der (baseSpecs ℕ) (HeapTypicality.effects ℕ)
    (.eqLab M loop (hv cell loop) M) :=
  silent_address (.var .z) .emp (K := M) (.stoup (by decide))

example : EqLab M loop (hv cell loop) M := base_sound reset

-- Check a live input and the behavior of the original loop.
example : Heap.single 0 (.name 1) ∈ M.at .unit 0 := by
  refine ⟨SepAlg.emp, _, rfl, ⟨.name 1, ?_⟩, SepAlg.join_comm (SepAlg.join_emp _)⟩
  simp only [Model.val]
  rfl

example (w : Heap ℕ) : (model ℕ).M.Diverges (loop.den .unit 0) w := by
  rw [show loop.den .unit 0 = ⊥ from silent_bottom _ _ _]
  exact Machine.diverges_bot _

end SSA.AddressSimulation.Client
