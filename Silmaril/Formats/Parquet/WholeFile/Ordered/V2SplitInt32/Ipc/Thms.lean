module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Ipc.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Thms
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Ipc.Bounds
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Ipc.Stream

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Ipc

open Silmaril.Relational
open Arrow.RecursiveSchema hiding Schema Limits Error

variable {o : Output} {s : Schema} {gs : List (Scan.Columns s Cell)}

theorem schema_width : (schema s).fields.length = s.width := List.length_ofFn

/-- The identity projection preserves name, nullability and signed type at every ordinal. -/
theorem schema_position (i : Fin s.width) :
    (schema s).fields[i.val]? = some (.node (s.kind i).1 ((s.kind i).2 == .optional) (.wire .int32) []) :=
  V2Plain.Binary.schema_position (identity s) i

theorem batch_count (g : Scan.Columns s Cell) :
    (batch g).rowCount = g.rowCount ∧ (batch g).rows.length = g.rowCount :=
  V2Plain.Binary.batch_count (identity s) (liftGroup g)

/-- Every position exists. Its inner option preserves null or the original signed word. -/
theorem batch_column (g : Scan.Columns s Cell) (i : Fin s.width) :
    (batch g).rows.map (·[i.val]?) = (g.values i).map (fun v => some (v.map Binary.Rows.Value.int32)) :=
  V2Plain.Binary.batch_column (identity s) (liftGroup g) i

/-- Numeric bounds on the cuts suffice for the existing mixed writer. -/
theorem writer_bounds (caps : Bounds o s (cuts gs)) :
    V2Plain.Binary.Writer.Bounds o.arrow (identity s) (gs.map liftGroup) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Ipc.writer_bounds caps

/-- Exact cumulative gates before serialization. An empty batch still counts. -/
theorem preflight_iff (ns : List Nat) :
    preflight o s ns = .ok () ↔ ns.length ≤ o.arrow.schema.ipc.batches ∧
      ns.sum ≤ o.totalRows ∧ s.width * ns.sum ≤ o.totalCells ∧ wireSize s ns ≤ o.maxBytes :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Ipc.preflight_iff ns

/-- Every successful emission has native readback and respects all four
cumulative caps, including the actual serialized length. -/
theorem emit_checked {bytes : KBytes} (ok : emit o gs = .ok bytes) :
    Binary.Stream.Writer.Readback o.arrow (schema s) (gs.map batch) bytes ∧
      gs.length ≤ o.arrow.schema.ipc.batches ∧ (cuts gs).sum ≤ o.totalRows ∧
      s.width * (cuts gs).sum ≤ o.totalCells ∧ bytes.len ≤ o.maxBytes :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Ipc.emit_checked ok

/-- Numeric caps and required-slot presence suffice for exact signed V5
emission. The stream size includes the schema, every record and EOS. -/
theorem emit_exact (slots : ∀ g ∈ gs, RequiredSlots g) (caps : Bounds o s (cuts gs)) :
    emit o gs = .ok (wire s gs) ∧ (wire s gs).len = wireSize s (cuts gs) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Ipc.emit_exact slots caps

/-- Each group contributes one record, even when its row count is zero. -/
theorem read_exact (slots : ∀ g ∈ gs, RequiredSlots g) (caps : Bounds o s (cuts gs)) :
    let bytes := wire s gs
    ∃ t, Binary.Stream.read o.arrow bytes = .ok t ∧ t.schema = schema s ∧
      t.schemaEnd = 8 + schemaSize s ∧ t.batches.map (·.observed) = gs.map batch ∧
      t.terminal = .eos gs.length (bytes.len - 8) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Ipc.read_exact slots caps

/-- An empty group and no groups flatten to no rows but have distinct checked streams. -/
theorem zero_record (g : Scan.Columns s Cell) (empty : g.rowCount = 0) (caps : Bounds o s [0]) :
    emit o (s := s) [] = .ok (wire s []) ∧ emit o [g] = .ok (wire s [g]) ∧
      (batch g).rows = [] ∧ (wire s []).len < (wire s [g]).len :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Ipc.zero_record g empty caps

variable {l : Limits} {r : Root}

/-- Source errors take priority over all output limits, regardless of the completed prefix. -/
theorem read_error {src : Bytes} {got : Schema} {done : List (Scan.Columns got Cell)}
    {e : Snapshot.Error V2SplitInt32.Error} (failed : readAll l s src = .ok ⟨got, ⟨done, .readError e⟩⟩) :
    convert l o s src = .error (.source e) := by rw [convert, failed]

/-- Successful conversion requires a complete native source and bounds the
returned bytes and observations. It makes no peak-allocation guarantee. -/
theorem convert_checked {source bytes} (ok : convert l o s source = .ok bytes) :
    ∃ (got : Schema) (groups : List (Scan.Columns got Cell)),
      readAll l s source = .ok ⟨got, ⟨groups, .eos⟩⟩ ∧
      Binary.Stream.Writer.Readback o.arrow (schema got) (groups.map batch) bytes ∧
      groups.length ≤ o.arrow.schema.ipc.batches ∧ (cuts groups).sum ≤ o.totalRows ∧
      got.width * (cuts groups).sum ≤ o.totalCells ∧ bytes.len ≤ o.maxBytes :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Ipc.convert_checked ok

/-- From the original footer and page witnesses and numeric bounds, derive
checked emission and exact native readback at all original cuts. The
flattened observation alone forgets the cuts. Layout is independent. -/
theorem convert_file (f : File l r)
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
        Arrow.EnvelopeWire o.arrow.schema.ipc bytes.toList (bytes.len - 8) .eos :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Ipc.convert_file f caps

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Ipc
