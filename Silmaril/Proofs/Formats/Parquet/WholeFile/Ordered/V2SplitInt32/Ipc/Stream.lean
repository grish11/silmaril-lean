module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Ipc.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Thms
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Ipc.Bounds
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback.Thms
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Writer.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Thms

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Ipc

open Silmaril.Formats Silmaril.Relational
open Parquet.WholeFile.Ordered.V2SplitInt32 Parquet.WholeFile.Ordered.V2SplitInt32.Ipc
open Arrow.RecursiveSchema hiding Schema Limits Error
open Parquet.WholeFile.Ordered.V2Plain.Binary.Readback (emit_groups read_groups)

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

private theorem lifted (slots : ∀ g ∈ gs, RequiredSlots g) :
    ∀ g ∈ gs.map liftGroup, Parquet.WholeFile.Ordered.V2Plain.Binary.RequiredSlots (identity s) g := by
  intro g h
  obtain ⟨c, mem, rfl⟩ := List.mem_map.mp h
  exact slots c mem

public theorem emit_exact (slots : ∀ g ∈ gs, RequiredSlots g) (caps : Bounds o s (cuts gs)) :
    emit o gs = .ok (wire s gs) ∧ (wire s gs).len = wireSize s (cuts gs) := by
  have pre := (preflight_iff (cuts gs)).mpr ⟨caps.batches, caps.rows, caps.cells, caps.bytes⟩
  have emitted : Binary.Stream.Writer.emit o.arrow (schema s) (gs.map batch) = .ok (wire s gs) := by
    unfold batch
    simpa only [schema, wire, List.map_map, Function.comp_def] using
      emit_groups (identity s) (lifted slots) (writer_bounds caps)
  have size := wire_length slots caps
  have room := size.le.trans caps.bytes
  refine ⟨?_, size⟩
  simp [emit, pre, emitted, Nat.not_lt.mpr room, Except.mapError, bind, Except.bind, pure, Except.pure]

public theorem read_exact (slots : ∀ g ∈ gs, RequiredSlots g) (caps : Bounds o s (cuts gs)) :
    let bytes := wire s gs
    ∃ t, Binary.Stream.read o.arrow bytes = .ok t ∧ t.schema = schema s ∧
      t.schemaEnd = 8 + schemaSize s ∧ t.batches.map (·.observed) = gs.map batch ∧
      t.terminal = .eos gs.length (bytes.len - 8) := by
  unfold batch
  simpa only [wire, schema, schemaSize, List.length_map, List.map_map, Function.comp_def] using
    read_groups (identity s) (lifted slots) (writer_bounds caps)

public theorem zero_record (g : Scan.Columns s Cell) (empty : g.rowCount = 0) (caps : Bounds o s [0]) :
    emit o (s := s) [] = .ok (wire s []) ∧ emit o [g] = .ok (wire s [g]) ∧
      (batch g).rows = [] ∧ (wire s []).len < (wire s [g]).len := by
  have larger : wireSize s [] < wireSize s [0] := by
    simp [wireSize]
    omega
  have none : Bounds o s [] :=
    ⟨caps.fields, caps.depth, caps.metadata, caps.signedMetadata, by simp, by simp, by simp,
      larger.le.trans caps.bytes, by simp⟩
  have slots : RequiredSlots g := by
    intro i _ v mem
    have h : g.values i = [] := List.eq_nil_of_length_eq_zero ((g.length_eq i).trans empty)
    change v ∈ g.values i at mem
    rw [h] at mem
    cases mem
  obtain ⟨absent, a⟩ := emit_exact (gs := []) (by simp) none
  obtain ⟨one, b⟩ := emit_exact (gs := [g]) (by simpa using slots) (by simpa [cuts, empty] using caps)
  have count := (Parquet.WholeFile.Ordered.V2Plain.Binary.batch_count (identity s) (liftGroup g)).2
  refine ⟨absent, one, List.eq_nil_of_length_eq_zero (count.trans empty), ?_⟩
  rw [a, b]
  simpa [cuts, empty] using larger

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
  obtain ⟨t, read, fields, cursor, groups, eos⟩ := read_exact slots room
  have pulled := (Binary.Stream.read_iff.mp read).1
  refine ⟨by rw [convert, f.readAll_eos.1]; exact written, by rw [len, counts],
    t, read, Binary.Stream.readTrace_wire pulled, fields, cursor, groups, ?_, ?_,
    eos, (Binary.Stream.readTrace_eos pulled eos).2.1⟩
  · rw [← f.counts.1]
    simpa [Function.comp_def, batch, Parquet.WholeFile.Ordered.V2Plain.Binary.batch, liftGroup] using
      congrArg (List.map (·.rowCount)) groups
  · change (t.batches.map (fun b => b.observed.rows)).flatten =
      (f.groups.map AlignedColumns.toRows).flatten.map row
    have observations := congrArg (List.map (·.rows)) groups
    rw [List.map_flatten, List.map_map]
    simp only [List.map_map] at observations
    exact congrArg List.flatten observations

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Ipc
