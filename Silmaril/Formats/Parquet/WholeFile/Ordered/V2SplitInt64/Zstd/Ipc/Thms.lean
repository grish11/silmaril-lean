module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd.Ipc.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Ipc.Thms
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd.Ipc.Stream

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd.Ipc

open Silmaril.Relational
export V2Int64.Ipc (schema_position batch_column batch_count)

open Arrow.RecursiveSchema hiding Schema Limits Error
open V2Int64.Ipc.Record (metadataSize)

variable {o : Output} {s : Schema} {l : Zstd.Limits} {r : Root}

/-- Input and traversal errors precede all target gates. No completed
prefix is returned as IPC, whatever the output budget. -/
theorem read_error {src : Bytes} {got : Schema} {done : List (Scan.Columns got Cell)}
    {e : Snapshot.Error Zstd.Error} (failed : Zstd.readAll l s src = .ok ⟨got, ⟨done, .readError e⟩⟩) :
    convert l o s src = .error (.source e) := by rw [convert, failed]

/-- Opening, binding and the complete prefix follow from the original footer
and earlier chains. The only failure premise is the indexed next-group error.
For every target budget the converter returns that error and no bytes. -/
theorem prefix_error (src : Origin l r) (size : src.bytes.length ≤ l.maxFileBytes)
    (fit : Fits l src.schema src.metadata) {j : Nat} (hj : j < src.metadata.rowGroups.length)
    {done : List (Scan.Columns src.schema Cell)}
    (earlier : List.Forall₂ (GroupWire l src.bytes src.schema) (src.metadata.rowGroups.take j) done)
    {reason : Error}
    (failed : ∀ (s : Snapshot.Checked) (bs : Bindings s src.schema),
      s.bytes = src.bytes → s.footer = src.footer → s.metadata = src.metadata →
      (∀ i, (bs i).columnOrdinal = i.val ∧ (bs i).leaf = leaf (src.schema.kind i)) →
      s.groupAt j = some src.metadata.rowGroups[j] → group l bs j src.metadata.rowGroups[j] = .error reason) :
    done.length = j ∧
      Zstd.readAll l src.schema src.bytes = .ok ⟨src.schema, ⟨done, .readError (.decode j reason)⟩⟩ ∧
      convert l o src.schema src.bytes = .error (.source (.decode j reason)) ∧
      ∀ bytes, convert l o src.schema src.bytes ≠ .ok bytes := by
  obtain ⟨count, err⟩ := src.prefix_error size fit hj earlier failed
  have no := read_error (o := o) err
  exact ⟨count, err, no, by simp [no]⟩

/-- The file, group, row and cell gates for the source are independent of IPC. -/
theorem over_budget (f : Zstd.File l r) (other : Zstd.Limits) (same : other.snapshot = l.snapshot)
    (short : ¬(f.bytes.length ≤ other.maxFileBytes ∧ Fits other f.schema f.metadata)) :
    convert other o f.schema f.bytes = .error (.source (.input .budget)) := by
  rw [convert, f.over_budget other same short]

/-- On either admitted root grammar even target refusals agree with the
existing bounded emitter on the original groups. No layout premise. -/
theorem convert_eq (f : Zstd.File l r) (admit : f.admitted) :
    convert l o f.schema f.bytes = (V2SplitInt64.Ipc.emit o f.groups).mapError .target := by
  rw [convert, (f.readAll_eos admit).1]

/-- Every successful return requires complete source EOS and respects all
four aggregate output caps. Peak allocation is outside this contract. -/
theorem convert_checked {source bytes} (ok : convert l o s source = .ok bytes) :
    ∃ (got : Schema) (groups : List (Scan.Columns got Cell)),
      Zstd.readAll l s source = .ok ⟨got, ⟨groups, .eos⟩⟩ ∧
      Binary.Stream.Writer.Readback o.arrow (schema got) (groups.map batch) bytes ∧
      groups.length ≤ o.arrow.schema.ipc.batches ∧ (cuts groups).sum ≤ o.totalRows ∧
      got.width * (cuts groups).sum ≤ o.totalCells ∧ bytes.len ≤ o.maxBytes :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd.Ipc.convert_checked ok

/-- Independent footer and page evidence, source admission and numeric
target bounds suffice. Each batch keeps its cut and signed nullable slots.
Flattened rows alone forget the cuts. The terminal envelope ends at EOF. -/
theorem convert_file (f : Zstd.File l r) (admit : f.admitted)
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
        Arrow.EnvelopeWire o.arrow.schema.ipc bytes.toList (bytes.len - 8) .eos ∧
        bytes.len - 8 + 8 = bytes.len :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd.Ipc.convert_file f admit caps

/-- Given independent source admission and the schema and per-record bounds,
the four aggregate caps are necessary and sufficient for a successful return. -/
theorem aggregate_iff (f : Zstd.File l r) (admit : f.admitted)
    (fields : V2Int64.Ipc.SchemaBounds o.arrow f.schema)
    (records : ∀ n ∈ f.metadata.rowGroups.map (·.numRows.toNat), V2Int64.Ipc.Record.RecordBounds o.arrow f.schema.width n) :
    let ns := f.metadata.rowGroups.map (·.numRows.toNat)
    (∃ bytes, convert l o f.schema f.bytes = .ok bytes) ↔
      ns.length ≤ o.arrow.schema.ipc.batches ∧ ns.sum ≤ o.totalRows ∧
      f.schema.width * ns.sum ≤ o.totalCells ∧ wireSize f.schema ns ≤ o.maxBytes :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd.Ipc.aggregate_iff f admit fields records

/-- One zero-row group still needs a positive original span per leaf
by `File.chunk_at`. Its record adds metadata and an envelope. -/
theorem one_empty (f : Zstd.File l r) (admit : f.admitted)
    (one : f.metadata.rowGroups.map (·.numRows.toNat) = [0]) (caps : Bounds o f.schema [0]) :
    let bytes := wire f.schema f.groups
    convert l o f.schema f.bytes = .ok bytes ∧
      bytes.len = (wire f.schema []).len + 8 + metadataSize f.schema.width ∧ bytes ≠ wire f.schema [] :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd.Ipc.one_empty f admit one caps

/-- No groups means just the schema and EOS. Per-record bounds are vacuous. -/
theorem no_groups (f : Zstd.File l r) (admit : f.admitted)
    (none : f.metadata.rowGroups = []) (caps : Bounds o f.schema []) :
    convert l o f.schema f.bytes = .ok (wire f.schema []) := by
  have empty : f.groups = [] := List.eq_nil_of_length_eq_zero (by simpa [none] using f.ordered.length_eq.symm)
  simpa only [empty] using (convert_file f admit (by simpa [none] using caps)).1

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd.Ipc
