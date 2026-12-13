module

import Silmaril.Cerberus.Bmc.PwTCell.V2.Thms

namespace Silmaril.Cerberus.Bmc.PwTCell

open Machine Machine.PwTTrace Semantics.PwT

-- Identical values do not identify RF sources.
example : verdict 255 255 255 0 = some .inconsistent ∧
    verdict 255 255 255 1 = some .accepted ∧
    verdict 255 255 255 2 = some .witnessRejected := by
  simp [verdict_eq]

-- Project only the load, while still executing the preceding store.
private def reads (a : Action) : List Action := if a.isRead then [a] else []

example (i v : Byte) : Trace.Runs (projectedStep memory id reads) i [load v] v := by
  apply (realizes_sound (P := result v v) ?_).2
  exact (accepted_readout_iff ..).mp
    ⟨1, _, (accepted_iff ..).mpr ⟨rfl, rfl⟩, readout_eq .., rfl⟩

-- Two unrelated witnesses for the same output cannot replace a common word.
private def silent (_ : Action) : List Action := []

example : Observes (result 1 0) silent [] ∧
    Trace.Runs (projectedStep memory id silent) 0 [] 0 ∧
    ¬ Realizes (result 1 0) memory id silent 0 [] 0 := by
  exact ⟨(observes_result_iff ..).mpr rfl, .refl _, by simp [realizes_result_iff]⟩

end Silmaril.Cerberus.Bmc.PwTCell
