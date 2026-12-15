module

public import Silmaril.Machine.MemInterface.V2.Sail.StoreBuffering.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.StoreBuffering.Correspondence

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.StoreBuffering

open V2.X86

/-- No completing SC execution of the source program can return two zeros. -/
theorem sc_forbidden : [0, 0] ∉ scOutcomes program :=
  Proofs.sc_forbidden

/-- With zeroed memory and empty initial FIFOs, both reads can see zero
and both stores can subsequently propagate before the final observation. -/
theorem tso_allowed : [0, 0] ∈ tsoOutcomes program :=
  Proofs.tso_allowed

/-- With the same byte projection, every complete SC outcome is also a
complete, drained TSO outcome. This direction is independent of the litmus. -/
theorem sc_subset_tso (p : Silmaril.Semantics.While.PProgram Bool UInt8 X86FenceKind) :
    scOutcomes p ⊆ tsoOutcomes p :=
  Proofs.sc_subset_tso p

/-- Strict inclusion after forgetting all timing and store events. -/
theorem strict : scOutcomes program ⊂ tsoOutcomes program :=
  ⟨sc_subset_tso program, fun h => sc_forbidden (h tso_allowed)⟩

end Silmaril.Machine.MemInterface.V2.Sail.StoreBuffering
