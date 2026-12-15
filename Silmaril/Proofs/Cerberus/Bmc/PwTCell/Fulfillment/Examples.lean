module

import Silmaril.Cerberus.Bmc.PwTCell.Fulfillment.Thms
import Silmaril.Machine.PwTTrace.Fulfillment.Thms

namespace Silmaril.Cerberus.Bmc.PwTCell

open Semantics.PwT

-- A full schedule cannot start with a load. This says nothing about
-- the first visible action after projecting away initial writes.
private theorem no_leading_load {P : Model} {rf : Fulfillment.RF} (h : Fulfillment.Complete P rf)
    (v : Byte) (xs : List Action) : ¬ Machine.PwTTrace.Schedule P (load v :: xs) := by
  rintro ⟨f, labels, order⟩
  obtain ⟨i, _, lt, _⟩ :=
    Machine.PwTTrace.last_write h f labels order ⟨0, Nat.zero_lt_succ _⟩ rfl
  exact Nat.not_lt_zero i.val lt

-- Equal payloads and visible observations do not identify sources.
private theorem same_readout (v : Byte) :
    readout v v v 0 = readout v v v 1 ∧
    ¬ Fulfillment.Complete (withInitial v v v) (selected 0) ∧
    Fulfillment.Complete (withInitial v v v) (selected 1) := by
  simp [readout_eq, selected_iff]

-- The stale read from the observation guide fails on both carriers.
private theorem stale_unfulfilled :
    BaseWitness.checkPreexec pre () (candidate 0 1 0 0).witness = true ∧
    (¬ ∃ rf, Fulfillment.Complete (result 1 0) rf) ∧
    (∀ k, ¬ Fulfillment.Complete (withInitial 0 1 0) (selected k)) := by
  exact ⟨stale_read.2.1, by simp [result_fulfilled_iff], by simp [selected_iff]⟩

end Silmaril.Cerberus.Bmc.PwTCell
