module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.Ipc.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.Thms
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Writer.Thms
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.Ipc.Bounds
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.Ipc.Source

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.Ipc

open Silmaril.Relational
open Arrow.RecursiveSchema.Binary hiding Schema
open V2Plain

variable {ipc : Stream.Limits} {s : Schema}

/-- Fields are ordinary Binary at their original positions. The inner option
separates null from present empty even when neither advances the offset. -/
theorem position (g : Scan.Columns s Cell) (i : Fin s.width) :
    (schema s).fields[i.val]? = some (.node (s.kind i).1 ((s.kind i).2 == .optional) .binary []) ∧
      (batch g).rows.map (·[i.val]?) =
        (g.values i).map (fun v => some (v.map fun xs => Rows.Value.binary xs.toList)) :=
  ⟨Binary.schema_position (allFields s) i, Binary.batch_column (allFields s) (columns g) i⟩

open Arrow.RecursiveSchema.Batch.Writer (listOffsets binary_offset_at)

/-- Every offset word in the shared Binary buffer, including its final word,
is the nonnegative signed-i32 prefix sum of reconstructed octet counts. -/
theorem offset_at {g : Scan.Columns s Cell} (h : RecordBounds ipc g) (i : Fin s.width)
    {j : Nat} (bound : j ≤ g.rowCount) :
    let sizes := (Binary.Writer.Column.windows (g.values i)).map List.length
    (Arrow.Writer.emitWords 4 (listOffsets sizes)).readLE (4 * j) 4 = some (sizes.take j).sum ∧
      (sizes.take j).sum < 2^31 :=
  binary_offset_at (h.offsets i) (by simpa [Binary.Writer.Column.windows, g.length_eq] using bound)

variable {l : V2Bytes.Limits} {r : Root}

/-- Either independent root grammar suffices. IPC preserves every cut,
including zero-row records, and the flattened rows of the original table.
No supplementary file layout certificate is used or inferred. -/
theorem convert_file (f : V2Bytes.File l r) (h : Bounds ipc f.groups) :
    let bytes := wire f.groups
    convert l ipc f.schema f.bytes = .ok bytes ∧
      Stream.Writer.Construction ipc (schema f.schema) (f.groups.map batch) bytes ∧
      ∃ t offset, Stream.read ipc bytes = .ok t ∧ Stream.TraceWire ipc bytes t ∧
        t.schema = schema f.schema ∧ t.batches.map (·.observed) = f.groups.map batch ∧
        t.batches.map (·.observed.rowCount) = f.metadata.rowGroups.map (·.numRows.toNat) ∧
        t.batches.flatMap (·.observed.rows) = f.denote.rows.map row ∧
        t.terminal = .eos f.groups.length offset ∧ offset + 8 = bytes.len :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.Ipc.convert_file f h

/-- Schema, framed records and the eight-byte terminal marker. -/
theorem wire_length (f : V2Bytes.File l r) (h : Bounds ipc f.groups) :
    (wire f.groups).len = 8 + schemaSize f.schema +
      (f.groups.map fun g => 8 + recordSize f.schema + bodySize g).sum + 8 :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.Ipc.wire_length h (fun g mem i => f.required g mem i)

/-- Even at zero rows there is one padded offset word per field. -/
theorem zero_record {g : Scan.Columns s Cell} (zero : g.rowCount = 0) (h : Bounds ipc [g]) :
    (batch g).rows = [] ∧ bodySize g = 8 * s.width ∧
      (wire [g]).len = (wire (s := s) []).len + 8 + recordSize s + 8 * s.width ∧
      wire [g] ≠ wire (s := s) [] :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.Ipc.zero_record zero h

/-- No IPC prefix escapes when a source terminates in a read error. -/
theorem read_error {bytes : Bytes} {got : Schema} {gs : List (Scan.Columns got Cell)}
    {e : Snapshot.Error V2Bytes.Error}
    (failed : readAll l s bytes = .ok ⟨got, ⟨gs, .readError e⟩⟩) :
    convert l ipc s bytes = .error (.source e) := by
  unfold convert
  rw [failed]

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.Ipc
