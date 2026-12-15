module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Thms
public import Silmaril.Formats.Arrow.StreamWriter.Window.Defs
import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Writer.Thms
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.Extent
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.Plan
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.Write
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.Read
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.Stream

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record

open Silmaril.Relational
open Arrow.RecursiveSchema hiding Schema Limits Error
open Binary.Stream.Writer (access emit serializeBatch Readback emit_wire)
open Arrow.RecursiveSchema.Batch.Writer (planWith encode padded)
open Arrow.StreamWriter (Window)
open Arrow.RecursiveSchema.Stream (Completed)

variable {s : V2Int64.Schema} {ipc : Binary.Stream.Limits}

/-- Eight-byte signed words need no tail padding. -/
theorem extent_eq (n : Nat) :
    extent n = padded ((n + 7) / 8) + 8 * n ∧ extent n % 8 = 0 :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.extent_eq n

/-- Each original ordinal has an aligned validity buffer followed by its signed words. -/
theorem buffers_at (g : Scan.Columns s Cell) (i : Fin s.width) :
    let bs := (record g.rowCount (columns g)).metadata.buffers
    let base := i.val * extent g.rowCount
    let v := (g.rowCount + 7) / 8
    bs[2 * i.val]? = some ⟨base, v⟩ ∧ bs[2 * i.val + 1]? = some ⟨base + padded v, 8 * g.rowCount⟩ ∧
      base % 8 = 0 ∧ (base + padded v) % 8 = 0 :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.buffers_at g i

variable (g : Scan.Columns s Cell)

/-- The checked planner constructs exactly the independent nodes and packed body. -/
theorem plan_record (slots : RequiredSlots g) (caps : RecordBounds ipc s.width g.rowCount) :
    ∃ p, planWith access ipc (schema s) (batch g) = .ok p ∧
      encode g.rowCount p = record g.rowCount (columns g) ∧
      p.parts.size = 2 * s.width ∧ p.bodyBytes = s.width * extent g.rowCount :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.plan_record g slots caps

/-- Header-inclusive size and acceptance of the message and body. -/
theorem frame_record (slots : RequiredSlots g) (caps : RecordBounds ipc s.width g.rowCount) :
    let r := record g.rowCount (columns g)
    Arrow.StreamWriter.emitFrame ipc.schema.ipc r.message r.body = .ok (frame g) ∧
      (frame g).len = 8 + metadataSize s.width + s.width * extent g.rowCount :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.frame_record g slots caps

/-- The actual batch writer returns this exact framed record. -/
theorem serialize_record (slots : RequiredSlots g) (caps : RecordBounds ipc s.width g.rowCount) :
    serializeBatch ipc (schema s) (batch g) = .ok (frame g) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.serialize_record g slots caps

/-- At any aligned cursor in a well-formed stream, recover the complete
ordered batch and advance by exactly its frame extent. -/
theorem read_record_at (slots : RequiredSlots g) (caps : RecordBounds ipc s.width g.rowCount)
    {input : KBytes} {start : Nat} (wf : input.wf = true) (aligned : start % 8 = 0)
    (atRecord : Window (frame g) input start) :
    ∃ f, Batch.readFrame ipc (schema s) input start = .ok f ∧
      Binary.Stream.observer.decode f = .ok (batch g) ∧
      f.next = start + (frame g).len ∧ f.next % 8 = 0 :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.read_record_at g slots caps wf aligned atRecord

/-- A zero-row batch adds an envelope and metadata, even though it adds no rows. -/
theorem zero_record (zero : g.rowCount = 0)
    (caps : RecordBounds ipc s.width g.rowCount) :
    (batch g).rows = [] ∧ (wire s [g]).len = (wire s []).len + 8 + metadataSize s.width ∧
      wire s [g] ≠ wire s [] :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.zero_record g zero caps

variable {groups : List (Scan.Columns s Cell)}

/-- Exact total including one framed record per group and the eight-byte EOS. -/
theorem wire_length (slots : ∀ g ∈ groups, RequiredSlots g) (caps : Bounds ipc s groups) :
    (wire s groups).len = 8 + schemaSize s +
      (groups.map fun g => 8 + metadataSize s.width + s.width * extent g.rowCount).sum + 8 :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.wire_length slots caps

/-- Native strict readback of the independently specified bytes through EOS. -/
theorem read_groups (slots : ∀ g ∈ groups, RequiredSlots g) (caps : Bounds ipc s groups) :
    let bytes := wire s groups
    ∃ trace, Binary.Stream.read ipc bytes = .ok trace ∧ trace.schema = schema s ∧
      trace.schemaEnd = 8 + schemaSize s ∧ trace.batches.map Completed.observed = groups.map batch ∧
      trace.terminal = .eos groups.length (bytes.len - 8) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.read_groups slots caps

/-- All checked writer gates, including readback and the depth-limited comparison. -/
theorem emit_groups (slots : ∀ g ∈ groups, RequiredSlots g) (caps : Bounds ipc s groups) :
    emit ipc (schema s) (groups.map batch) = .ok (wire s groups) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.emit_groups slots caps

variable {l : V2Int64.Limits}

/-- All per-batch budgets can be established from the footer row counts. -/
theorem Bounds.of_footer (f : Compatible.File l) (decl : SchemaBounds ipc f.schema)
    (count : f.metadata.rowGroups.length ≤ ipc.schema.ipc.batches)
    (rows : ∀ n ∈ f.metadata.rowGroups.map (·.numRows.toNat), RecordBounds ipc f.schema.width n) :
    Bounds ipc f.schema f.groups :=
  ⟨decl, f.ordered.length_eq ▸ count,
    fun g mem => rows g.rowCount (f.counts.1 ▸ List.mem_map_of_mem mem)⟩

/-- Admission for both root spellings. Requiredness follows from the original
definition masks. No IPC or source success premise and no layout check. -/
theorem convert_file (f : Compatible.File l) (caps : Bounds ipc f.schema f.groups) :
    let bytes := wire f.schema f.groups
    convert l ipc f.schema f.bytes = .ok bytes ∧
      Readback ipc (schema f.schema) (f.groups.map batch) bytes := by
  have ok := emit_groups (fun g mem i => required f g mem i) caps
  exact ⟨(convert_eq f ipc).trans (congrArg (Except.mapError Failure.writer) ok), (emit_wire ok).2⟩

theorem convert_strict (f : V2Int64.File l) (caps : Bounds ipc f.schema f.groups) :
    let bytes := wire f.schema f.groups
    convert l ipc f.schema f.bytes = .ok bytes ∧
      Readback ipc (schema f.schema) (f.groups.map batch) bytes :=
  convert_file (Compatible.ofStrict f) caps

/-- Retaining the original cuts implies equality of flattened ordered rows.
The latter alone could not distinguish missing zero-row records. -/
theorem file_observation (f : Compatible.File l) (caps : Bounds ipc f.schema f.groups) :
    let bytes := wire f.schema f.groups
    ∃ trace offset, Binary.Stream.read ipc bytes = .ok trace ∧ Binary.Stream.TraceWire ipc bytes trace ∧
      trace.schema = schema f.schema ∧ trace.batches.map (·.observed) = f.groups.map batch ∧
      trace.batches.map (·.observed.rowCount) = f.metadata.rowGroups.map (·.numRows.toNat) ∧
      trace.batches.flatMap (·.observed.rows) = f.denote.rows.map row ∧
      trace.terminal = .eos f.groups.length offset ∧ offset + 8 = bytes.len :=
  readback f (convert_file f caps).1

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record
