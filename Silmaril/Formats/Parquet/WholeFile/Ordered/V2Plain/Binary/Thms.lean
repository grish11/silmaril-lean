module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Reader.Thms
import Silmaril.Semantics.Relational.Table.Thms
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary

open Silmaril.Relational
open Arrow.RecursiveSchema.Binary hiding Kind

variable {s : Scan.Schema String Kind} {limits : Int32ByteArrayGroup.Limits}

/-- The recursive V5 writer selects the ordinary Binary tag and extracts
each present value without interpreting any octet as text. -/
theorem byteArray_payload (name : String) (layout : FlatColumn.Layout) (bytes : Bytes) :
    field (name, .byteArray layout) = .node name (layout == .optional) .binary [] ∧
      Arrow.RecursiveSchema.Binary.Kind.binary.tag = 4 ∧
      Stream.Writer.access.binary (value (.byteArray layout) bytes) = some bytes.toList :=
  ⟨rfl, rfl, rfl⟩

theorem schema_position (q : Scan.Projection s) (j : Fin q.width) :
    (schema q).fields[j.val]? = some (field (s.kind (q.index j))) := by simp [schema]

theorem batch_count (q : Scan.Projection s) (g : Scan.Columns s Value) :
    (batch q g).rowCount = g.rowCount ∧ (batch q g).rows.length = g.rowCount := by
  simp [batch]

/-- The outer option witnesses an existing output position. The inner
option preserves nulls and maps each present value at the source ordinal. -/
theorem batch_column (q : Scan.Projection s) (g : Scan.Columns s Value) (j : Fin q.width) :
    (batch q g).rows.map (·[j.val]?) =
      (g.values (q.index j)).map (fun v => some (v.map (value (s.kind (q.index j)).2))) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.batch_column q g j

/-- Every required source slot is present by its original page witness. -/
theorem required (file : File limits) (g : Scan.Columns file.schema Value) (mem : g ∈ file.groups)
    (i : Fin file.schema.width) (req : (file.schema.kind i).2.layout = .required)
    (v : Option (Value (file.schema.kind i).2)) (hv : v ∈ g.values i) : v.isSome :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.required file g mem i req v hv

theorem requiredSlots (file : File limits) (q : Scan.Projection file.schema)
    (g : Scan.Columns file.schema Value) (mem : g ∈ file.groups) : RequiredSlots q g :=
  fun j => required file g mem (q.index j)

theorem checkRows_of_required (q : Scan.Projection s) (g : Scan.Columns s Value)
    (slots : RequiredSlots q g) (depth : Nat) :
    ∃ checked, Rows.checkRows (depth + 1) (schema q).fields 0 (batch q g).rows = .ok checked :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.checkRows_of_required q g slots depth

/-- The native Arrow declaration check accepts every projected group at
positive depth. Required presence follows from the original page witnesses. -/
theorem checkRows (file : File limits) (q : Scan.Projection file.schema)
    (g : Scan.Columns file.schema Value) (mem : g ∈ file.groups) (depth : Nat) :
    ∃ checked, Rows.checkRows (depth + 1) (schema q).fields 0 (batch q g).rows = .ok checked :=
  checkRows_of_required q g (requiredSlots file q g mem) depth

/-- If the native recursive Binary writer accepts the projected batches,
its strict reader observes exactly the groups and the projected Parquet
table through EOS. This does not assert admission by a Parquet converter. -/
theorem emit_readback (file : File limits) (fits : file.ReaderFits) (q : Scan.Projection file.schema)
    {ipc : Stream.Limits} {wire : KBytes}
    (written : Stream.Writer.emit ipc (schema q) (file.groups.map (batch q)) = .ok wire) :
    WholeFile.Ordered.readFile limits file.bytes = .ok file.denote ∧
      ∃ trace offset, Stream.read ipc wire = .ok trace ∧ Stream.TraceWire ipc wire trace ∧
        trace.schema = schema q ∧ trace.batches.map (·.observed) = file.groups.map (batch q) ∧
        trace.batches.flatMap (·.observed.rows) = file.denote.rows.map (row q) ∧
        trace.terminal = .eos file.groups.length offset ∧ offset + 8 = wire.len :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.emit_readback file fits q written

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary
