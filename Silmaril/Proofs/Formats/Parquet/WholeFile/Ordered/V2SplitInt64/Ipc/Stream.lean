module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Ipc.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Writer.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Thms

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Ipc

open Silmaril.Formats Silmaril.Relational
open Parquet.WholeFile.Ordered.V2SplitInt64 Parquet.WholeFile.Ordered.V2SplitInt64.Ipc
open Arrow.RecursiveSchema hiding Schema Limits Error
open Parquet.WholeFile.Ordered.V2Int64.Ipc.Record (emit_groups read_groups wire_length)

variable {o : Output} {s : Schema} {gs : List (Scan.Columns s Cell)}

public theorem preflight_iff (ns : List Nat) :
    preflight o s ns = .ok () ↔ ns.length ≤ o.arrow.schema.ipc.batches ∧
      ns.sum ≤ o.totalRows ∧ s.width * ns.sum ≤ o.totalCells ∧ wireSize s ns ≤ o.maxBytes := by
  by_cases b : o.arrow.schema.ipc.batches < ns.length
  · simp [preflight, b, Nat.not_le.mpr b, bind, Except.bind, throw, throwThe]
  by_cases r : o.totalRows < ns.sum
  · simp [preflight, Arrow.Body.checkBudget, Output.observation, b, r, Nat.not_le.mpr r,
      Except.mapError, bind, Except.bind]
  by_cases c : o.totalCells < s.width * ns.sum
  · simp [preflight, Arrow.Body.checkBudget, Output.observation, b, r, c, Nat.not_le.mpr c,
      Except.mapError, bind, Except.bind]
  simp [preflight, Arrow.Body.checkBudget, Output.observation, b, r, c, Nat.le_of_not_gt b,
    Nat.le_of_not_gt r, Nat.le_of_not_gt c, Except.mapError, bind, Except.bind, pure, Except.pure]

public theorem emit_checked {bytes : KBytes} (ok : emit o gs = .ok bytes) :
    Binary.Stream.Writer.Readback o.arrow (schema s) (gs.map batch) bytes ∧
      gs.length ≤ o.arrow.schema.ipc.batches ∧ (cuts gs).sum ≤ o.totalRows ∧
      s.width * (cuts gs).sum ≤ o.totalCells ∧ bytes.len ≤ o.maxBytes := by
  unfold emit at ok
  cases h : preflight o s (cuts gs) with
  | error e => simp [h, bind, Except.bind] at ok
  | ok v =>
    obtain ⟨count, rows, cells, _⟩ := (preflight_iff _).mp h
    cases written : Binary.Stream.Writer.emit o.arrow (schema s) (gs.map batch) with
    | error e => simp [h, written, Except.mapError, bind, Except.bind] at ok
    | ok data =>
      simp only [h, written, Except.mapError, bind, Except.bind] at ok
      split at ok
      · contradiction
      · cases Except.ok.inj ok
        exact ⟨(Binary.Stream.Writer.emit_wire written).2, by simpa [cuts] using count, rows, cells, by omega⟩

private theorem record_bounds (caps : Bounds o s (cuts gs)) :
    Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.Bounds o.arrow s gs :=
  ⟨caps.schema, by simpa [cuts] using caps.batches,
    fun g mem => caps.records _ (List.mem_map_of_mem mem)⟩

public theorem emit_exact (slots : ∀ g ∈ gs, RequiredSlots g) (caps : Bounds o s (cuts gs)) :
    emit o gs = .ok (wire s gs) ∧ (wire s gs).len = wireSize s (cuts gs) := by
  have pre := (preflight_iff (cuts gs)).mpr ⟨caps.batches, caps.rows, caps.cells, caps.bytes⟩
  have bound := record_bounds caps
  have emitted := emit_groups slots bound
  have size : (wire s gs).len = wireSize s (cuts gs) := by
    simpa only [wireSize, cuts, List.map_map, Function.comp_def] using wire_length slots bound
  have room := size.le.trans caps.bytes
  refine ⟨?_, size⟩
  simp [emit, pre, emitted, Nat.not_lt.mpr room, Except.mapError, bind, Except.bind, pure, Except.pure]

variable {l : Limits} {r : Root}

public theorem convert_checked {source bytes} (ok : convert l o s source = .ok bytes) :
    ∃ (got : Schema) (groups : List (Scan.Columns got Cell)),
      readAll l s source = .ok ⟨got, ⟨groups, .eos⟩⟩ ∧
      Binary.Stream.Writer.Readback o.arrow (schema got) (groups.map batch) bytes ∧
      groups.length ≤ o.arrow.schema.ipc.batches ∧ (cuts groups).sum ≤ o.totalRows ∧
      got.width * (cuts groups).sum ≤ o.totalCells ∧ bytes.len ≤ o.maxBytes := by
  unfold convert at ok
  cases opened : readAll l s source with
  | error e => simp [opened] at ok
  | ok event =>
    obtain ⟨got, groups, term⟩ := event
    rw [opened] at ok
    cases term <;> try contradiction
    exact ⟨got, groups, rfl, emit_checked ok⟩

public theorem convert_file (f : File l r)
    (caps : Bounds o f.schema (f.metadata.rowGroups.map (·.numRows.toNat))) :
    let bytes := wire f.schema f.groups
    convert l o f.schema f.bytes = .ok bytes ∧
      bytes.len = wireSize f.schema (f.metadata.rowGroups.map (·.numRows.toNat)) ∧
      ∃ trace, Binary.Stream.read o.arrow bytes = .ok trace ∧ Binary.Stream.TraceWire o.arrow bytes trace ∧
        trace.schema = schema f.schema ∧ trace.schemaEnd = 8 + schemaSize f.schema ∧
        trace.batches.map (·.observed) = f.groups.map batch ∧
        trace.batches.map (·.observed.rowCount) = f.metadata.rowGroups.map (·.numRows.toNat) ∧
        trace.batches.flatMap (·.observed.rows) = f.denote.rows.map row ∧
        trace.terminal = .eos f.groups.length (bytes.len - 8) ∧
        Arrow.EnvelopeWire o.arrow.schema.ipc bytes.toList (bytes.len - 8) .eos := by
  have counts : cuts f.groups = f.metadata.rowGroups.map (·.numRows.toNat) := f.counts.1
  have room : Bounds o f.schema (cuts f.groups) := counts.symm ▸ caps
  have slots : ∀ g ∈ f.groups, RequiredSlots g := fun g mem i => f.required g mem i
  obtain ⟨written, len⟩ := emit_exact slots room
  obtain ⟨t, read, fields, cursor, groups, eos⟩ := read_groups slots (record_bounds room)
  have pulled := (Binary.Stream.read_iff.mp read).1
  refine ⟨by rw [convert, f.readAll_eos.1]; exact written, by rw [len, counts],
    t, read, Binary.Stream.readTrace_wire pulled, fields, cursor, groups, ?_, ?_,
    eos, (Binary.Stream.readTrace_eos pulled eos).2.1⟩
  · rw [← f.counts.1]
    simpa [Function.comp_def, batch] using congrArg (List.map (·.rowCount)) groups
  · change (t.batches.map (fun b => b.observed.rows)).flatten =
      (f.groups.map AlignedColumns.toRows).flatten.map row
    have observations := congrArg (List.map (·.rows)) groups
    rw [List.map_flatten, List.map_map]
    simp only [List.map_map] at observations
    exact congrArg List.flatten observations

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Ipc
