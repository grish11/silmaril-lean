module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Ipc.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Thms
public import Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Stream.Thms
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Ipc.Bridge

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Ipc

open Silmaril.Relational
open Arrow.Writer.FixedSizeBinary
open Arrow.MetadataWriter.FixedSizeBinarySchema (WidthOK)

variable {s : Schema} {l : Limits} {r : Root} {o : Stream.Limits}

/-- The original fixed-byte leaf determines the positional name, requiredness and valid width. -/
theorem position (f : File l r) (i : Fin f.schema.width) :
    f.metadata.schema.tail[i.val]? = some (leaf (f.schema.kind i)) ∧
      (fields f.schema)[i.val]? = some (field f.schema i) ∧ WidthOK (field f.schema i).width :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Ipc.position f i

/-- All opaque slots and nulls at this position fit the original declaration. -/
theorem slots (f : File l r) (g : Scan.Columns f.schema Cell) (mem : g ∈ f.groups)
    (i : Fin f.schema.width) :
    let c : Record.Column := ⟨field f.schema i, g.values i⟩
    (batch g).columns[i.val]? = some c ∧ c.Shape g.rowCount :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Ipc.slots f g mem i

/-- Compute exact canonical bytes from original footer cuts and per-leaf widths. -/
theorem accounting (f : File l r) :
    (f.groups.map batch).map Stream.Batch.rows = cuts f ∧
      Stream.byteCount (fields f.schema) (f.groups.map batch) = streamBytes f.schema (cuts f) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Ipc.accounting f

/-- On either root grammar only numeric target limits remain. No layout premise. -/
theorem admission (f : File l r) :
    Stream.Admitted o (fields f.schema) (f.groups.map batch) ↔ Bounds o f.schema (cuts f) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Ipc.admission f

/-- Exact checked conversion from independently witnessed original bytes. -/
theorem convert_iff (f : File l r) {bytes : KBytes} :
    convert l o f.schema f.bytes = .ok bytes ↔
      Bounds o f.schema (cuts f) ∧ bytes = Stream.wire (fields f.schema) (f.groups.map batch) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Ipc.convert_iff f

/-- One record per original group, including empty groups, and one exact terminal EOS. -/
theorem file_readback (f : File l r) (caps : Bounds o f.schema (cuts f)) :
    let bytes := Stream.wire (fields f.schema) (f.groups.map batch)
    let t := Stream.expected (fields f.schema) (f.groups.map batch)
    convert l o f.schema f.bytes = .ok bytes ∧ Stream.read o bytes = .ok t ∧
      Stream.Prefix o bytes t ∧ Arrow.StreamWriter.Window Arrow.StreamWriter.eos bytes t.eosOffset ∧
      t.eosOffset + 8 = bytes.len ∧ bytes.len = streamBytes f.schema (cuts f) ∧
      t.fields = fields f.schema ∧ t.batches = f.groups.map batch ∧ t.records.map Record.Result.rows = cuts f :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Ipc.file_readback f caps

/-- In the trace recovered by file_readback, cursor j ends after exactly the first j+1 groups. -/
theorem group_at (f : File l r) (j : Nat) (h : j < f.groups.length) :
    let g := f.groups[j]
    let next := Stream.schemaEnd (fields f.schema) + (((cuts f).take (j + 1)).map (recordBytes f.schema)).sum
    (Stream.expected (fields f.schema) (f.groups.map batch)).records[j]? =
      some ⟨g.rowCount, (batch g).columns, next⟩ :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Ipc.group_at f j h

/-- Each empty group adds a full record envelope and metadata beyond the no-group size. -/
theorem zero_rows (f : File l r) (caps : Bounds o f.schema (cuts f))
    (empty : ∀ n ∈ cuts f, n = 0) :
    (Stream.wire (fields f.schema) (f.groups.map batch)).len =
      Stream.schemaEnd (fields f.schema) +
        f.metadata.rowGroups.length * (8 + Record.metadataSize f.schema.width) + 8 :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Ipc.zero_rows f caps empty

/-- Opening errors precede all target gates. -/
theorem open_error {bytes : Bytes} {cause : Snapshot.Error V2SplitFixed.Error}
    (failed : readAll l s bytes = .error cause) :
    convert l o s bytes = .error (.source cause) := by rw [convert, failed]

/-- Even a nonempty completed prefix yields no successful IPC bytes.
This is a statement about the return value for every target budget. -/
theorem read_error {bytes : Bytes} {schema : Schema} {gs : List (Scan.Columns schema Cell)}
    {cause : Snapshot.Error V2SplitFixed.Error}
    (failed : readAll l s bytes = .ok ⟨schema, ⟨gs, .readError cause⟩⟩) :
    convert l o s bytes = .error (.source cause) ∧ ∀ b, convert l o s bytes ≠ .ok b := by
  simp [convert, failed]

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Ipc
