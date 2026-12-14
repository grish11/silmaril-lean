module

public import Silmaril.X86.BrookesRA.Publication.Defs

public section

namespace Silmaril.X86.BrookesRA.Publication.Proofs

open Silmaril.Semantics.BrookesRA
open Silmaril.Semantics.BrookesRA.Publication

theorem admissible (v : UInt8) (seen : Bool) :
    (candidate v seen).Wf = true ∧ (candidate v seen).Ra := by
  cases seen <;> constructor
  · rfl
  · exact (MemoryModel.Lattice.ra_iff_check (by rfl)).mpr (by rfl)
  · rfl
  · exact (MemoryModel.Lattice.ra_iff_check (by rfl)).mpr (by rfl)

/-- Both graph observations are realized at once by the closed typed
program, whose joined view points at the coherence-last byte. -/
theorem realizes {M : Model} (m : M.hasConcrete) (v : UInt8) (seen : Bool) :
    Hits (race M v ()) zero start one (finish v) ((), read (candidate v seen)) ∧
      points one (release v) ∧ (release v).val = finalValue (candidate v seen) := by
  refine ⟨?_, rfl, rfl⟩
  cases seen
  · exact stale m v
  · exact published m v

end Silmaril.X86.BrookesRA.Publication.Proofs
