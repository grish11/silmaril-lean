module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Join.Thms
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Thms
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer.Plan
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer.Frame
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer.Stream

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer

open Silmaril.Relational
open Arrow.RecursiveSchema.Batch.Writer (planWith encode)
open Arrow.RecursiveSchema.Binary.Stream.Writer (access serializeSchema serializeBatch serialize agrees)
open RecursiveSchema.Tree.Physical.Rows.Events (Signature)
open RecursiveSchema.Tree.Physical.Rows.Events.ToIpc (convert)

variable {ipc : Arrow.RecursiveSchema.Binary.Stream.Limits} {s : Scan.Schema String WholeFile.Kind}

/-- Field count, depth and the exact padded name and vector extents
suffice for the native V5 schema frame. -/
theorem serialize_schema (q : Scan.Projection s)
    (width : q.width ≤ ipc.schema.ipc.fields) (depth : q.width > 0 → ipc.schema.depth > 0)
    (metadata : schemaSize q ≤ ipc.schema.ipc.metadataBytes) (signed : schemaSize q < 2^31) :
    serializeSchema ipc.schema (Binary.schema q) = .ok (header q) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer.serialize_schema
    q width depth metadata signed

/-- Frame one aligned group independently of its source codec. -/
theorem frame_group (q : Scan.Projection s) (g : Scan.Columns s WholeFile.Value)
    (slots : RequiredSlots q g) (caps : RecordBounds ipc g.rowCount (columns q g)) :
    let cs := columns q g
    let r := record g.rowCount cs
    Arrow.StreamWriter.emitFrame ipc.schema.ipc r.message r.body = .ok (frame g.rowCount cs) ∧
      (frame g.rowCount cs).len = 8 + metadataSize cs + (cs.map Column.extent).sum :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer.frame_record q g slots caps

/-- The schema, aligned groups and required slots determine the entire
serialized stream under the numerical output bounds. -/
theorem serialize_groups (q : Scan.Projection s) {groups : List (Scan.Columns s WholeFile.Value)}
    (slots : ∀ g ∈ groups, RequiredSlots q g) (caps : Bounds ipc q groups) :
    serialize ipc (Binary.schema q) (groups.map (Binary.batch q)) = .ok (wire q groups) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer.serialize_groups q slots caps

variable {limits : Int32ByteArrayGroup.Limits} (file : File limits) (q : Scan.Projection file.schema)
  (g : Scan.Columns file.schema WholeFile.Value)

/-- The native planner accepts the independent projected rows. Packing
its plan gives the independent nodes, descriptors and body exactly. -/
theorem plan_record (mem : g ∈ file.groups) (caps : RecordBounds ipc g.rowCount (columns q g)) :
    ∃ p, planWith access ipc (Binary.schema q) (Binary.batch q g) = .ok p ∧
      encode g.rowCount p = record g.rowCount (columns q g) ∧
      p.parts.size = ((columns q g).map Column.bufferCount).sum ∧
      p.bodyBytes = ((columns q g).map Column.extent).sum :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer.plan_record
    q g (requiredSlots file q g mem) caps

/-- Validity, integer, offset and data pieces are well-formed byte trees. -/
theorem pieces_wf (cs : List Column) : ∀ b ∈ cs.flatMap Column.pieces, b.wf = true :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer.pieces_wf cs

/-- The independently packed message passes framing at its calculated extent. -/
theorem frame_record (mem : g ∈ file.groups) (caps : RecordBounds ipc g.rowCount (columns q g)) :
    let cs := columns q g
    let r := record g.rowCount cs
    Arrow.StreamWriter.emitFrame ipc.schema.ipc r.message r.body = .ok (frame g.rowCount cs) ∧
      (frame g.rowCount cs).len = 8 + metadataSize cs + (cs.map Column.extent).sum :=
  frame_group q g (requiredSlots file q g mem) caps

/-- Every record passes the actual metadata readback and body checks.
The frame retains its explicit row count even at zero width. -/
theorem serialize_record (mem : g ∈ file.groups) (caps : RecordBounds ipc g.rowCount (columns q g)) :
    serializeBatch ipc (Binary.schema q) (Binary.batch q g) = .ok (frame g.rowCount (columns q g)) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer.serialize_record
    q g (requiredSlots file q g mem) caps

/-- Serialize the independent schema and one checked frame per group
in footer order, followed by EOS. No whole-stream read is assumed. -/
theorem serialize_file (caps : Bounds ipc q file.groups) :
    serialize ipc (Binary.schema q) (file.groups.map (Binary.batch q)) = .ok (wire q file.groups) :=
  serialize_groups q (requiredSlots file q) caps

/-- For an eligible physical source and these output limits, only
the native stream read and comparison can still refuse conversion. -/
theorem convert_serialized {caps : RecursiveSchema.Tree.Physical.Limits}
    (eligible : Physical.Open.Eligible file caps)
    (selection : (source : Signature) → Scan.Projection source)
    (bounds : Bounds ipc (Physical.Batch.request (selection (Physical.Batch.signature file.schema))) file.groups) :
    let q := Physical.Batch.request (selection (Physical.Batch.signature file.schema))
    let bytes := wire q file.groups
    convert limits.snapshot caps ipc file.bytes selection =
      match Arrow.RecursiveSchema.Binary.Stream.read ipc bytes with
      | .error cause => .error (.writer (.readback cause))
      | .ok trace =>
        if agrees ipc.schema.depth (Binary.schema q) (file.groups.map (Binary.batch q)) trace then .ok bytes
        else .error (.writer .readbackMismatch) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer.convert_serialized
    file eligible selection bounds

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer
