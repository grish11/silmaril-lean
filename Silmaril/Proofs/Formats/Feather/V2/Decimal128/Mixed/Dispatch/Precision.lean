module

public import Silmaril.Formats.Feather.V2.Decimal128.Mixed.Dispatch.Defs
import all Silmaril.Formats.Feather.V2.Decimal128.Mixed.Dispatch.Reader.Defs
import all Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed.Dispatch.Block
import Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed.Dispatch.Read
import all Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed.Precision
import all Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed.File.Read
import Silmaril.Formats.Feather.V2.Decimal128.Mixed.Compressed.Thms
import Silmaril.Formats.Feather.V2.Decimal128.Mixed.File.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed.Dispatch

open Temporal
open Silmaril.Formats.Arrow hiding Limits Error
open Silmaril.Formats.Feather.V2.Temporal Silmaril.Formats.Feather.V2.Decimal128
open Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Dispatch (Limits probe compressedTag)
open Silmaril.Formats.Feather.V2.Decimal128.Mixed.Dispatch

variable {limits : Limits} {input : KBytes} {ix : Mixed.File.Index} {e : Entry} {b : FileBlock}
  (w : Mixed.File.IndexAt limits.observation.ipc input ix)

variable {i j prior : Nat} {y : Mixed.Result}

private theorem visit_error (mem : e.block ∈ ix.blocks) (wire : BlockAt limits w e)
    (cap : Mixed.File.Budget limits.observation ix (prior + e.batch.rows))
    (localCap : LocalFits limits input e) (obs : Mixed.File.Observed .physical ix e.batch y)
    (bad : e.batch.firstFailure j) :
    visit .checked limits input ix prior e.block = .error (.precision j) := by
  have read := (block_iff w mem wire prior y).mpr ⟨cap, localCap, obs⟩
  obtain ⟨before, v, after, split, rfl, good, bad⟩ := bad
  have err := first_bad before (split ▸ obs.2.2.1) good bad 0
  simp [visit, read, err, checkError, Except.mapError, bind, Except.bind]

public theorem indexed_precision_error (pos : ix.blocks[i]? = some e.block) (wire : BlockAt limits w e)
    (cap : Mixed.File.Budget limits.observation ix e.batch.rows)
    (localCap : LocalFits limits input e) (obs : Mixed.File.Observed .physical ix e.batch y)
    (bad : e.batch.firstFailure j) :
    readAt .physical limits input i = .ok (some y) ∧
      readAt .checked limits input i = .error (.record i (.precision j)) := by
  refine ⟨(indexed_iff w pos wire y).mpr ⟨cap, localCap, obs⟩, ?_⟩
  have err := visit_error (prior := 0) w (List.mem_of_getElem? pos) wire (by simpa using cap) localCap obs bad
  simp [readAt, Mixed.File.index w, pos, Option.mapM, err, Except.mapError, bind, Except.bind]

private theorem prefix_error {earlier : List Entry} {rest : List FileBlock}
    (sub : earlier.map Entry.block ⊆ ix.blocks) (mem : e.block ∈ ix.blocks)
    (good : ∀ t ∈ earlier, BlockAt limits w t ∧ LocalFits limits input t ∧ t.batch.valid .checked)
    (wire : BlockAt limits w e) (localCap : LocalFits limits input e)
    (cap : Mixed.File.Budget limits.observation ix (prior + totalRows earlier + e.batch.rows))
    (obs : Mixed.File.Observed .physical ix e.batch y) (bad : e.batch.firstFailure j) :
    readBlocks .checked limits input ix i prior (earlier.map Entry.block ++ e.block :: rest) =
      .error (.record (i + earlier.length) (.precision j)) := by
  induction earlier generalizing prior i with
  | nil =>
    simp only [totalRows, List.map_nil, List.sum_nil, Nat.add_zero] at cap
    have err := visit_error w mem wire cap localCap obs bad
    simp [readBlocks, err, Except.mapError, bind, Except.bind]
  | cons t ts ih =>
    obtain ⟨⟨record, fits, valid⟩, more⟩ := List.forall_mem_cons.mp good
    obtain ⟨z, observed⟩ := (File.exists_batch (ix := ix) t.batch).mpr valid
    have sum : totalRows (t :: ts) = t.batch.rows + totalRows ts := by simp [totalRows]
    rw [sum, ← Nat.add_assoc] at cap
    have le : prior + t.batch.rows ≤ prior + t.batch.rows + totalRows ts + e.batch.rows := by omega
    have budget : Mixed.File.Budget limits.observation ix (prior + t.batch.rows) :=
      ⟨le.trans cap.1, (Nat.mul_le_mul_left _ le).trans cap.2⟩
    have one := (visit_iff w (sub List.mem_cons_self) record prior z).mpr ⟨budget, fits, observed⟩
    have next := ih (i := i + 1) (fun _ h => sub (List.mem_cons_of_mem _ h)) more cap
    simp only [List.map_cons, List.cons_append, readBlocks, one, Except.mapError, bind, Except.bind,
      observed.2.1, next, List.length_cons]
    rw [show i + 1 + ts.length = i + (ts.length + 1) by omega]

public theorem first_precision_error {earlier : List Entry} {rest : List FileBlock}
    (order : ix.blocks = earlier.map Entry.block ++ e.block :: rest)
    (good : ∀ t ∈ earlier, BlockAt limits w t ∧ LocalFits limits input t ∧ t.batch.valid .checked)
    (wire : BlockAt limits w e) (localCap : LocalFits limits input e)
    (cap : Mixed.File.Budget limits.observation ix (totalRows earlier + e.batch.rows))
    (obs : Mixed.File.Observed .physical ix e.batch y) (bad : e.batch.firstFailure j) :
    read .checked limits input = .error (.record earlier.length (.precision j)) := by
  have sub : earlier.map Entry.block ⊆ ix.blocks := by rw [order]; exact fun _ h => List.mem_append_left _ h
  have mem : e.block ∈ ix.blocks := by simp [order]
  have err := prefix_error (i := 0) (prior := 0) (rest := rest) w sub mem good wire localCap
    (by simpa using cap) obs bad
  simp [Mixed.Dispatch.read, Mixed.File.index w, order, err, Except.mapError, bind, Except.bind]

end Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed.Dispatch
