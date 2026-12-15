module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Ipc.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Layout.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Ipc.Thms
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Ipc.Stream

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Ipc

open Silmaril.Relational
export V2Int64.Ipc (schema_position batch_column batch_count)

open Arrow.RecursiveSchema hiding Schema Limits Error
open V2Int64.Ipc.Record (metadataSize)

variable {mode : Mode} {o : Output} {s : Schema} {l : Lz4Raw.Limits} {r : Root}

/-- Input and traversal errors precede all target gates. No completed
prefix is returned as IPC, whatever the output budget. -/
theorem read_error {src : Bytes} {got : Schema} {done : List (Scan.Columns got Cell)}
    {e : Snapshot.Error Lz4Raw.Error} (failed : Lz4Raw.readAll l s src = .ok ⟨got, ⟨done, .readError e⟩⟩) :
    convert mode l o s src = .error (.source e) := by rw [convert, failed]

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
      Lz4Raw.readAll l src.schema src.bytes = .ok ⟨src.schema, ⟨done, .readError (.decode j reason)⟩⟩ ∧
      convert mode l o src.schema src.bytes = .error (.source (.decode j reason)) ∧
      ∀ bytes, convert mode l o src.schema src.bytes ≠ .ok bytes := by
  obtain ⟨count, err⟩ := src.prefix_error size fit hj earlier failed
  have no := read_error (mode := mode) (o := o) err
  exact ⟨count, err, no, by simp [no]⟩

/-- The file, group, row and cell gates for the source are independent of IPC. -/
theorem over_budget (f : Lz4Raw.File l r) (other : Lz4Raw.Limits) (same : other.snapshot = l.snapshot)
    (short : ¬(f.bytes.length ≤ other.maxFileBytes ∧ Fits other f.schema f.metadata)) :
    convert mode other o f.schema f.bytes = .error (.source (.input .budget)) := by
  rw [convert, f.over_budget other same short]

/-- On either admitted root grammar even target refusals agree with the
existing bounded emitter on the original groups once the selected gate holds. -/
theorem convert_eq (f : Lz4Raw.File l r) (admit : f.admitted)
    (layout : mode = .requireLayout → f.toOrigin.LocalLayout) :
    convert mode l o f.schema f.bytes = (V2SplitInt64.Ipc.emit o f.groups).mapError .target :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Ipc.convert_eq f admit layout

/-- Every successful return requires complete source EOS and respects all
four aggregate output caps. Peak allocation is outside this contract. -/
theorem convert_checked {source bytes} (ok : convert mode l o s source = .ok bytes) :
    mode.layoutOK l s source = true ∧
    ∃ (got : Schema) (groups : List (Scan.Columns got Cell)),
      Lz4Raw.readAll l s source = .ok ⟨got, ⟨groups, .eos⟩⟩ ∧
      Binary.Stream.Writer.Readback o.arrow (schema got) (groups.map batch) bytes ∧
      groups.length ≤ o.arrow.schema.ipc.batches ∧ (cuts groups).sum ≤ o.totalRows ∧
      got.width * (cuts groups).sum ≤ o.totalCells ∧ bytes.len ≤ o.maxBytes :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Ipc.convert_checked ok

/-- In layout-required mode, independent footer and frame chains suffice
to turn the comparison on a successful return into the full certificate. -/
theorem layout_required (src : Origin l r) (chains : src.Chains) {bytes : KBytes}
    (ok : convert .requireLayout l o src.schema src.bytes = .ok bytes) : src.LocalLayout :=
  (src.layout_iff chains).2.mp (convert_checked ok).1

/-- After complete source EOS, an invalid layout takes precedence over any target refusal. -/
theorem layout_refused (f : Lz4Raw.File l r) (admit : f.admitted) (bad : ¬ f.toOrigin.LocalLayout) :
    convert .requireLayout l o f.schema f.bytes = .error .layout := by
  have no := mt f.layout_iff.mp bad
  simp [convert, (f.readAll_eos admit).1, Mode.layoutOK, no]

/-- Independent footer and page evidence, admission in the selected mode and numeric
target bounds suffice. Each batch keeps its cut and signed nullable slots.
Flattened rows alone forget the cuts. The terminal envelope ends at EOF. -/
theorem convert_file (f : Lz4Raw.File l r) (admit : f.admitted)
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
        bytes.len - 8 + 8 = bytes.len :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Ipc.convert_file f admit layout caps

/-- Given admission in the selected mode and the schema and per-record bounds,
the four aggregate caps are necessary and sufficient for a successful return. -/
theorem aggregate_iff (f : Lz4Raw.File l r) (admit : f.admitted)
    (layout : mode = .requireLayout → f.toOrigin.LocalLayout)
    (fields : V2Int64.Ipc.SchemaBounds o.arrow f.schema)
    (records : ∀ n ∈ f.metadata.rowGroups.map (·.numRows.toNat), V2Int64.Ipc.Record.RecordBounds o.arrow f.schema.width n) :
    let ns := f.metadata.rowGroups.map (·.numRows.toNat)
    (∃ bytes, convert mode l o f.schema f.bytes = .ok bytes) ↔
      ns.length ≤ o.arrow.schema.ipc.batches ∧ ns.sum ≤ o.totalRows ∧
      f.schema.width * ns.sum ≤ o.totalCells ∧ wireSize f.schema ns ≤ o.maxBytes :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Ipc.aggregate_iff f admit layout fields records

/-- One zero-row group still needs a positive original span per leaf
by `File.chunk_at`. Its record adds metadata and an envelope. -/
theorem one_empty (f : Lz4Raw.File l r) (admit : f.admitted)
    (layout : mode = .requireLayout → f.toOrigin.LocalLayout)
    (one : f.metadata.rowGroups.map (·.numRows.toNat) = [0]) (caps : Bounds o f.schema [0]) :
    let bytes := wire f.schema f.groups
    convert mode l o f.schema f.bytes = .ok bytes ∧
      bytes.len = (wire f.schema []).len + 8 + metadataSize f.schema.width ∧ bytes ≠ wire f.schema [] :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Ipc.one_empty f admit layout one caps

/-- No groups means just the schema and EOS. Per-record bounds are vacuous. -/
theorem no_groups (f : Lz4Raw.File l r) (admit : f.admitted)
    (layout : mode = .requireLayout → f.toOrigin.LocalLayout)
    (none : f.metadata.rowGroups = []) (caps : Bounds o f.schema []) :
    convert mode l o f.schema f.bytes = .ok (wire f.schema []) := by
  have empty : f.groups = [] := List.eq_nil_of_length_eq_zero (by simpa [none] using f.ordered.length_eq.symm)
  simpa only [empty] using (convert_file f admit layout (by simpa [none] using caps)).1

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Ipc
