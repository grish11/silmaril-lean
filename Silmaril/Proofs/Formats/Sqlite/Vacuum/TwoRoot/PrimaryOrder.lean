module

public import Silmaril.Formats.Sqlite.Schema.Clustered.Defs
import Silmaril.Formats.Sqlite.Integrity.Physical.Thms
import Silmaril.Formats.Sqlite.Schema.Clustered.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.Vacuum.TwoRoot

open Silmaril.Formats.Sqlite

/-- The original two-root check tests strict order only at adjacent slots.
Transitivity supplies all-pairs order, and strictness excludes duplicate keys. -/
theorem primaryOrder_iff (rows : List Schema.Clustered.Row) :
    Integrity.adjacentOk (fun a b => decide (a < b)) (rows.map Schema.Clustered.Row.key) = true ↔
      Schema.Clustered.OrderedKeys rows ∧ Schema.Clustered.UniqueKeys rows := by
  rw [Integrity.adjacentOk_iff]
  simp only [decide_eq_true_eq]
  exact ⟨fun h => (Schema.Clustered.strict_iff rows).mp h.pairwise,
    fun h => ((Schema.Clustered.strict_iff rows).mpr h).isChain⟩

end Silmaril.Proofs.Formats.Sqlite.Vacuum.TwoRoot
