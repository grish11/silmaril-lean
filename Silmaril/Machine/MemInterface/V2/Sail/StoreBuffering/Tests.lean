module

import Silmaril.Machine.MemInterface.V2.Sail.StoreBuffering.Thms
import Silmaril.Semantics.While.Quotation.Defs

namespace Silmaril.Machine.MemInterface.V2.Sail.StoreBuffering

open scoped Silmaril.Semantics.While
open Silmaril.Semantics.While (PProgram)
open Silmaril.X86.MemoryModel.Tso

-- Instantiate the same experiment in the grammar with no barrier leaves.
private def worker (b : Bool) : PProgram Bool UInt8 PEmpty :=
  pwhile%[loc(b) := 1; if rel((· == ·), loc(!b), 0) then { skip } else { skip }]

private def unfenced : PProgram Bool UInt8 PEmpty := .par (worker false) (worker true)

private theorem included : Observation.includeNoFence unfenced = program := rfl

example : [0, 0] ∉ Observation.handler Observation.noFenceSC address Litmus.zeroMem
    (.instructions (fun _ _ => True) (fun es _ => es.flatMap loaded)) unfenced := by
  rw [Observation.View.instructions, Observation.noFenceSC_complete,
    Function.comp_apply, included, ← Observation.handler_eq_machine]
  exact sc_forbidden

example : [0, 0] ∈ Observation.handler Observation.noFenceTSO address (xembed Litmus.zeroMem)
    (.instructions (fun _ s => ∀ t, s.buffer t = []) (fun es _ => es.flatMap loaded)) unfenced := by
  rw [Observation.View.instructions, Observation.noFenceTSO_complete,
    Function.comp_apply, included, ← Observation.handler_eq_machine]
  exact tso_allowed

end Silmaril.Machine.MemInterface.V2.Sail.StoreBuffering
