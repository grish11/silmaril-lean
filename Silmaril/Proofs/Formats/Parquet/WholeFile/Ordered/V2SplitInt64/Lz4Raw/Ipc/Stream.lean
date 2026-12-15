module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Ipc.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Layout.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Ipc.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Thms

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Ipc

open Silmaril.Formats Silmaril.Relational
open Parquet.WholeFile.Ordered
open Parquet.WholeFile.Ordered.V2SplitInt64
open Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Ipc

open Arrow.RecursiveSchema hiding Schema Limits Error
open V2Int64.Ipc.Record (RequiredSlots metadataSize)

variable {mode : Mode} {o : Output} {s : Schema} {l : Lz4Raw.Limits} {r : Root}

public theorem layout_gate (f : Lz4Raw.File l r) (layout : mode = .requireLayout → f.toOrigin.LocalLayout) :
    mode.layoutOK l f.schema f.bytes = true := by
  cases mode
  · rfl
  · exact f.layout_iff.mpr (layout rfl)

public theorem convert_eq (f : Lz4Raw.File l r) (admit : f.admitted)
    (layout : mode = .requireLayout → f.toOrigin.LocalLayout) :
    convert mode l o f.schema f.bytes = (V2SplitInt64.Ipc.emit o f.groups).mapError .target := by
  simp only [convert, (f.readAll_eos admit).1, layout_gate f layout, ↓reduceIte]

public theorem convert_checked {source bytes} (ok : convert mode l o s source = .ok bytes) :
    mode.layoutOK l s source = true ∧
    ∃ (got : Schema) (groups : List (Scan.Columns got Cell)),
      Lz4Raw.readAll l s source = .ok ⟨got, ⟨groups, .eos⟩⟩ ∧
      Binary.Stream.Writer.Readback o.arrow (schema got) (groups.map batch) bytes ∧
      groups.length ≤ o.arrow.schema.ipc.batches ∧ (cuts groups).sum ≤ o.totalRows ∧
      got.width * (cuts groups).sum ≤ o.totalCells ∧ bytes.len ≤ o.maxBytes := by
  unfold convert at ok
  cases opened : Lz4Raw.readAll l s source with
  | error e => simp [opened] at ok
  | ok event =>
    obtain ⟨got, groups, term⟩ := event
    rw [opened] at ok
    cases term <;> try contradiction
    by_cases gate : mode.layoutOK l s source = true
    swap
    · simp [gate] at ok
    simp only [gate, ↓reduceIte] at ok
    cases emitted : V2SplitInt64.Ipc.emit o groups with
    | error e => simp [emitted, Except.mapError] at ok
    | ok data =>
      rw [emitted] at ok
      cases Except.ok.inj ok
      exact ⟨gate, got, groups, rfl, V2SplitInt64.Ipc.emit_checked emitted⟩

public theorem convert_file (f : Lz4Raw.File l r) (admit : f.admitted)
    (layout : mode = .requireLayout → f.toOrigin.LocalLayout)
    (caps : Bounds o f.schema (f.metadata.rowGroups.map (·.numRows.toNat))) :
    let bytes := wire f.schema f.groups
    convert mode l o f.schema f.bytes = .ok bytes ∧
      bytes.len = wireSize f.schema (f.metadata.rowGroups.map (·.numRows.toNat)) ∧
      ∃ trace, Binary.Stream.read o.arrow bytes = .ok trace ∧ Binary.Stream.TraceWire o.arrow bytes trace ∧
        trace.schema = schema f.schema ∧ trace.schemaEnd = 8 + schemaSize f.schema ∧
        trace.batches.map (·.observed) = f.groups.map batch ∧
        trace.batches.map (·.observed.rowCount) = f.metadata.rowGroups.map (·.numRows.toNat) ∧
        trace.batches.flatMap (·.observed.rows) = f.denote.rows.map row ∧
        trace.terminal = .eos f.groups.length (bytes.len - 8) ∧
        Arrow.EnvelopeWire o.arrow.schema.ipc bytes.toList (bytes.len - 8) .eos ∧
        bytes.len - 8 + 8 = bytes.len := by
  have counts : cuts f.groups = f.metadata.rowGroups.map (·.numRows.toNat) := f.counts.1
  have room : Bounds o f.schema (cuts f.groups) := counts.symm ▸ caps
  have slots : ∀ g ∈ f.groups, RequiredSlots g := fun g mem i => f.required g mem i
  obtain ⟨written, len⟩ := V2SplitInt64.Ipc.emit_exact slots room
  have records : V2Int64.Ipc.Record.Bounds o.arrow f.schema f.groups :=
    ⟨room.schema, by simpa [cuts] using room.batches, fun g h => room.records _ (List.mem_map_of_mem h)⟩
  obtain ⟨t, read, fields, cursor, groups, eos⟩ := V2Int64.Ipc.Record.read_groups slots records
  have pulled := (Binary.Stream.read_iff.mp read).1
  refine ⟨?_, by rw [len, counts],
    t, read, Binary.Stream.readTrace_wire pulled, fields, cursor, groups, ?_, ?_,
    eos, (Binary.Stream.readTrace_eos pulled eos).2⟩
  · rw [convert_eq f admit layout]
    exact congrArg (Except.mapError Failure.target) written
  · rw [← f.counts.1]
    simpa [Function.comp_def, batch] using congrArg (List.map (·.rowCount)) groups
  · change (t.batches.map (fun b => b.observed.rows)).flatten =
      (f.groups.map AlignedColumns.toRows).flatten.map row
    have observations := congrArg (List.map (·.rows)) groups
    rw [List.map_flatten, List.map_map]
    simp only [List.map_map] at observations
    exact congrArg List.flatten observations

public theorem aggregate_iff (f : Lz4Raw.File l r) (admit : f.admitted)
    (layout : mode = .requireLayout → f.toOrigin.LocalLayout)
    (fields : V2Int64.Ipc.SchemaBounds o.arrow f.schema)
    (records : ∀ n ∈ f.metadata.rowGroups.map (·.numRows.toNat), V2Int64.Ipc.Record.RecordBounds o.arrow f.schema.width n) :
    let ns := f.metadata.rowGroups.map (·.numRows.toNat)
    (∃ bytes, convert mode l o f.schema f.bytes = .ok bytes) ↔
      ns.length ≤ o.arrow.schema.ipc.batches ∧ ns.sum ≤ o.totalRows ∧
      f.schema.width * ns.sum ≤ o.totalCells ∧ wireSize f.schema ns ≤ o.maxBytes := by
  intro ns
  constructor
  · rintro ⟨bytes, ok⟩
    rw [convert_eq f admit layout] at ok
    change (V2SplitInt64.Ipc.emit o f.groups).mapError Failure.target = .ok bytes at ok
    have counts : cuts f.groups = ns := f.counts.1
    apply (V2SplitInt64.Ipc.preflight_iff ns).mp
    cases gate : V2SplitInt64.Ipc.preflight o f.schema ns with
    | ok _ => rfl
    | error e => simp [V2SplitInt64.Ipc.emit, counts, gate, Except.mapError, bind, Except.bind] at ok
  · rintro ⟨batches, rows, cells, size⟩
    exact ⟨_, (convert_file f admit layout ⟨fields, batches, rows, cells, size, records⟩).1⟩

public theorem one_empty (f : Lz4Raw.File l r) (admit : f.admitted)
    (layout : mode = .requireLayout → f.toOrigin.LocalLayout)
    (one : f.metadata.rowGroups.map (·.numRows.toNat) = [0]) (caps : Bounds o f.schema [0]) :
    let bytes := wire f.schema f.groups
    convert mode l o f.schema f.bytes = .ok bytes ∧
      bytes.len = (wire f.schema []).len + 8 + metadataSize f.schema.width ∧ bytes ≠ wire f.schema [] := by
  have counts := f.counts.1.trans one
  obtain ⟨g, groups, zero⟩ : ∃ g, f.groups = [g] ∧ g.rowCount = 0 := by
    cases e : f.groups with
    | nil => simp [e] at counts
    | cons g gs =>
      simp [e] at counts
      exact ⟨g, by rw [counts.2], counts.1⟩
  refine ⟨(convert_file f admit layout (one.symm ▸ caps)).1, ?_⟩
  rw [groups]
  exact (V2Int64.Ipc.Record.zero_record g zero (caps.records _ (by simp [zero]))).2

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Ipc
