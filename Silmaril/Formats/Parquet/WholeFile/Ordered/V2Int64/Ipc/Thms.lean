module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Compatible.Thms
import Silmaril.Semantics.Relational.Table.Thms
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Schema
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Source
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Stream

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc

open Silmaril.Relational
open Arrow.RecursiveSchema hiding Schema Limits Error
open Binary.Stream.Writer (serialize serializeBatch serializeSchema emit agrees)
open Arrow.RecursiveSchema.Stream.Writer (assemble writeRecordsWith)

variable {s : V2Int64.Schema} {l : V2Int64.Limits} {ipc : Binary.Stream.Limits}

theorem schema_position (i : Fin s.width) :
    (schema s).fields[i.val]? =
      some (.node (s.kind i).1 ((s.kind i).2 == .optional) (.wire .int64) []) := by simp [schema, field]

theorem batch_count (g : Scan.Columns s Cell) :
    (batch g).rowCount = g.rowCount ∧ (batch g).rows.length = g.rowCount := by simp [batch]

/-- The outer option witnesses an existing position even when its value is null. -/
theorem batch_column (g : Scan.Columns s Cell) (i : Fin s.width) :
    (batch g).rows.map (·[i.val]?) = (g.values i).map (fun v => some (v.map Binary.Rows.Value.int64)) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.batch_column g i

theorem required (f : Compatible.File l) (g : Scan.Columns f.schema Cell) (mem : g ∈ f.groups)
    (i : Fin f.schema.width) (req : (f.schema.kind i).2 = .required)
    (v : Option Int64) (hv : v ∈ g.values i) : v.isSome :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.required f g mem i req v hv

/-- Includes strict files via `Compatible.ofStrict`. Layout is a separate check. -/
theorem convert_eq (f : Compatible.File l) (ipc : Binary.Stream.Limits) :
    convert l ipc f.schema f.bytes =
      (emit ipc (schema f.schema) (f.groups.map batch)).mapError Failure.writer :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.convert_eq f ipc

/-- No prefix is published when a later group fails. -/
theorem read_error {bytes : Bytes} {got : V2Int64.Schema} {gs : List (Scan.Columns got Cell)}
    {e : Snapshot.Error V2Int64.Error} (failed : readAll l s bytes = .ok ⟨got, ⟨gs, .readError e⟩⟩) :
    convert l ipc s bytes = .error (.source e) := by rw [convert, failed]

theorem serialize_schema (caps : SchemaBounds ipc s) :
    serializeSchema ipc.schema (schema s) = .ok (header s) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.serialize_schema s caps

/-- Recover the exact declaration and cursor in front of any well-formed suffix. -/
theorem open_schema (caps : SchemaBounds ipc s) (suffix : KBytes) (valid : suffix.wf = true) :
    readFrameFor Binary.Kind ipc.schema (header s ++ suffix) = .ok (schema s, 8 + schemaSize s) ∧
      (header s).len = 8 + schemaSize s ∧ (header s).len % 8 = 0 :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.open_schema s caps suffix valid

/-- Only indexed record serialization remains in the serializer. The checked
writer also runs the strict reader and compares its observations. -/
theorem serialize_after_schema (caps : SchemaBounds ipc s) (groups : List (Scan.Columns s Cell))
    (room : groups.length ≤ ipc.schema.ipc.batches) :
    serialize ipc (schema s) (groups.map batch) =
      ((writeRecordsWith (serializeBatch ipc (schema s)) 0 (groups.map batch)).mapError
        (fun (i, e) => .batch i e)).map (assemble (header s)) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.serialize_after_schema caps groups room

theorem agrees_of_exact {depth : Nat} (deep : 0 < s.width → 0 < depth)
    (groups : List (Scan.Columns s Cell)) (trace : Binary.Stream.Trace)
    (fields : trace.schema = schema s) (cuts : trace.batches.map (·.observed) = groups.map batch) :
    agrees depth (schema s) (groups.map batch) trace = true :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.agrees_of_exact deep groups trace fields cuts

/-- No record budgets are needed when the original group list is empty. -/
theorem convert_empty (f : Compatible.File l) (empty : f.groups = []) (caps : SchemaBounds ipc f.schema) :
    convert l ipc f.schema f.bytes = .ok (header f.schema ++ Arrow.StreamWriter.eos) := by
  rw [convert_eq, empty, List.map_nil, Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.emit_empty caps]
  rfl

/-- Soundness on actual output bytes. The batch equality retains even empty
groups. The flattened observation forgets the cuts. -/
theorem readback (f : Compatible.File l) {bytes : KBytes} (written : convert l ipc f.schema f.bytes = .ok bytes) :
    ∃ trace offset, Binary.Stream.read ipc bytes = .ok trace ∧ Binary.Stream.TraceWire ipc bytes trace ∧
      trace.schema = schema f.schema ∧ trace.batches.map (·.observed) = f.groups.map batch ∧
      trace.batches.map (·.observed.rowCount) = f.metadata.rowGroups.map (·.numRows.toNat) ∧
      trace.batches.flatMap (·.observed.rows) = f.denote.rows.map row ∧
      trace.terminal = .eos f.groups.length offset ∧ offset + 8 = bytes.len :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.readback f written

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc
