module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Ipc.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.Thms
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Ipc.Stream

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Ipc

open Silmaril.Relational
open Arrow.RecursiveSchema hiding Schema Limits Error
export V2Int64.Ipc (schema_position batch_count batch_column)
export V2Int64.Ipc.Record (zero_record)

variable {o : Output} {s : Schema} {gs : List (Scan.Columns s Cell)}

/-- Exact cumulative gates before serialization. An empty batch still counts. -/
theorem preflight_iff (ns : List Nat) :
    preflight o s ns = .ok () ↔ ns.length ≤ o.arrow.schema.ipc.batches ∧
      ns.sum ≤ o.totalRows ∧ s.width * ns.sum ≤ o.totalCells ∧ wireSize s ns ≤ o.maxBytes :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Ipc.preflight_iff ns

/-- Every successful emission has native readback and respects all four
cumulative caps, including the actual serialized length. -/
theorem emit_checked {bytes : KBytes} (ok : emit o gs = .ok bytes) :
    Binary.Stream.Writer.Readback o.arrow (schema s) (gs.map batch) bytes ∧
      gs.length ≤ o.arrow.schema.ipc.batches ∧ (cuts gs).sum ≤ o.totalRows ∧
      s.width * (cuts gs).sum ≤ o.totalCells ∧ bytes.len ≤ o.maxBytes :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Ipc.emit_checked ok

/-- Numeric caps and required-slot presence suffice for exact signed V5
emission. The stream size includes the schema, every record and EOS. -/
theorem emit_exact (slots : ∀ g ∈ gs, RequiredSlots g) (caps : Bounds o s (cuts gs)) :
    emit o gs = .ok (wire s gs) ∧ (wire s gs).len = wireSize s (cuts gs) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Ipc.emit_exact slots caps

variable {l : Limits} {r : Root}

/-- Source errors take priority over all output limits, regardless of the completed prefix. -/
theorem read_error {src : Bytes} {got : Schema} {done : List (Scan.Columns got Cell)}
    {e : Snapshot.Error V2SplitInt64.Error} (failed : readAll l s src = .ok ⟨got, ⟨done, .readError e⟩⟩) :
    convert l o s src = .error (.source e) := by rw [convert, failed]

/-- Successful conversion requires a complete native source and bounds the
returned bytes and observations. It makes no peak-allocation guarantee. -/
theorem convert_checked {source bytes} (ok : convert l o s source = .ok bytes) :
    ∃ (got : Schema) (groups : List (Scan.Columns got Cell)),
      readAll l s source = .ok ⟨got, ⟨groups, .eos⟩⟩ ∧
      Binary.Stream.Writer.Readback o.arrow (schema got) (groups.map batch) bytes ∧
      groups.length ≤ o.arrow.schema.ipc.batches ∧ (cuts groups).sum ≤ o.totalRows ∧
      got.width * (cuts groups).sum ≤ o.totalCells ∧ bytes.len ≤ o.maxBytes :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Ipc.convert_checked ok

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
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Ipc.convert_file f caps

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Ipc
