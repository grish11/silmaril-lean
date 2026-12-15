module

public import Silmaril.Formats.Feather.V2.ByteView.Mixed.Defs
import Silmaril.Proofs.Formats.Feather.V2.ByteView.Mixed.Schema
import Silmaril.Proofs.Formats.Feather.V2.ByteView.Mixed.Metadata
import Silmaril.Proofs.Formats.Feather.V2.ByteView.Mixed.Plan
import Silmaril.Proofs.Formats.Feather.V2.ByteView.Mixed.Read

/-! Independent mixed IPC record laws for the existing Arrow reader.
The [flattened buffer order](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L1318-L1396)
is positional, including when view labels repeat. The converses fix
the original schema and frame. They do not invert the FlatBuffers parser. -/

public section

namespace Silmaril.Formats.Feather.V2.ByteView.Mixed

open Arrow

variable {ipc : Limits} {s : KBytes} {fs : List MixedFlat.Field}
  {length rows buffers entries perView total : Nat}

/-- Recover every original field in order, including its name, kind and nullability. -/
theorem schema_eq (h : SchemaBytes ipc s fs) : MixedFlat.readSchema ipc s = .ok fs :=
  Proofs.Formats.Feather.V2.ByteView.Mixed.schema_eq h

/-- Bind the initial stream schema to its checked envelope and next cursor. -/
theorem schema_frame {ipc : Limits} {input : KBytes} {size : Nat}
    (source : input.wf = true) (env : EnvelopeWire ipc input.toList 0 (.metadata size))
    (sch : SchemaBytes ipc (input.slice 8 size) fs) :
    MixedFlat.Stream.readSchemaFrame ipc input = .ok (fs, 8 + size) :=
  Proofs.Formats.Feather.V2.ByteView.Mixed.schema_frame source env sch

/-- Read the original node, descriptor and signed count vectors without reordering. -/
theorem metadata_eq {limits : MixedFlat.Limits} {m : MixedFlat.Metadata}
    (w : MetadataAt limits s fs m) :
    MixedFlat.readMetadata limits.observation.ipc limits.view.dataBuffers limits.totalDataBuffers fs s = .ok m :=
  Proofs.Formats.Feather.V2.ByteView.Mixed.metadata_eq w

/-- Reject missing or excess count entries before reading vector elements. -/
theorem cardinality_error (w : VectorsAt ipc s fs length rows buffers entries)
    (bad : entries ≠ fs.countP (·.kind.isView)) :
    MixedFlat.readMetadata ipc perView total fs s = .error (.countCardinality (fs.countP (·.kind.isView)) entries) :=
  Proofs.Formats.Feather.V2.ByteView.Mixed.cardinality_error w bad

/-- After admissible earlier counts, the sign check precedes the per-view cap.
The index is in the count vector. No later words are required. -/
theorem entry_error (w : VectorsAt ipc s fs length rows buffers entries)
    (arity : entries = fs.countP (·.kind.isView)) {front : List Nat} (i : Nat)
    (words : CountsAt s w.first perView front) (pos : front.length = i) (inside : i < entries)
    {n : Nat} (raw : s.readLE (w.first + 8 * i) 8 = some n) (bad : ¬ (n < 2^63 ∧ n ≤ perView)) :
    MixedFlat.readMetadata ipc perView total fs s =
      .error (if 2^63 ≤ n then .negativeCount i else .dataBufferLimit i) :=
  Proofs.Formats.Feather.V2.ByteView.Mixed.entry_error w arity i words pos inside raw bad

/-- The aggregate data-buffer limit applies to this record. -/
theorem total_error {cs : List Nat} (w : VectorsAt ipc s fs length rows buffers cs.length)
    (arity : cs.length = fs.countP (·.kind.isView)) (words : CountsAt s w.first perView cs)
    (bad : total < cs.sum) :
    MixedFlat.readMetadata ipc perView total fs s = .error .totalDataBufferLimit :=
  Proofs.Formats.Feather.V2.ByteView.Mixed.total_error w arity words bad

/-- The descriptor count must match the fixed and variadic portions exactly. -/
theorem descriptor_error {cs : List Nat} (w : VectorsAt ipc s fs length rows buffers cs.length)
    (arity : cs.length = fs.countP (·.kind.isView)) (words : CountsAt s w.first perView cs)
    (fit : cs.sum ≤ total) (bad : buffers ≠ (fs.map (·.kind.baseBuffers)).sum + cs.sum) :
    MixedFlat.readMetadata ipc perView total fs s =
      .error (.descriptorCount ((fs.map (·.kind.baseBuffers)).sum + cs.sum) buffers) :=
  Proofs.Formats.Feather.V2.ByteView.Mixed.descriptor_error w arity words fit bad

section

open Arrow.MixedFlat (Assignment Plan assign bindBatch)

/-- Replay any exact grouping. This structural law works independently of
the supported payload kinds and the initial error index. -/
theorem assign_eq {rows : Nat} {fs : List MixedFlat.Field} {ns : List FieldNode}
    {cs : List Nat} {bs : List Buffer} (a : Assignment rows fs ns cs bs) (i : Nat) :
    assign rows fs ns cs bs i = .ok a :=
  Proofs.Formats.Feather.V2.ByteView.Mixed.assign_eq a i

variable {limits : MixedFlat.Limits} {m : MixedFlat.Metadata} {body : KBytes}

/-- Recover the original plan. MixedFlat.Plan.ordered_disjoint and
Plan.buffer_exact apply to these very groups and regions. -/
theorem bind_eq (p : Plan fs m body) (padded : body.len % 8 = 0)
    (bound : body.len ≤ limits.observation.ipc.bodyBytes) (fields : fs.length ≤ limits.observation.ipc.fields)
    (rows : m.batch.rowCount ≤ limits.observation.ipc.rows)
    (within : Within limits.observation fs.length m.batch.rowCount) :
    bindBatch limits fs m body = .ok p :=
  Proofs.Formats.Feather.V2.ByteView.Mixed.bind_eq p padded bound fields rows within

end

variable {limits : MixedFlat.Limits} {input : KBytes} {r : MixedFlat.Stream.BatchRange}
  (w : FrameAt limits input fs r)

/-- Check the envelope and bind both slices and the declared padded length. -/
theorem frame_exact :
    readEnvelope limits.observation.ipc input r.offset = .ok (.metadata r.metadataSize) ∧
    (r.metadataSlice input).toList = (input.toList.drop (r.offset + 8)).take r.metadataSize ∧
    (r.bodySlice input).toList = (input.toList.drop r.bodyStart).take r.bodyLength ∧
    w.record.bodyLength = r.bodyLength :=
  Proofs.Formats.Feather.V2.ByteView.Mixed.frame_exact w

/-- The witnessed groups determine the exact nullable slots. In particular
MixedFlat.Events.readParsed_shape gives field order and every column length. -/
theorem parsed_iff (sch : SchemaBytes limits.observation.ipc s fs)
    (fit : Within limits.observation fs.length w.record.batch.rowCount) (result : MixedFlat.Observed) :
    MixedFlat.readParsed limits fs w.record (r.bodySlice input) = .ok result ↔
      result.rowCount = w.record.batch.rowCount ∧
        ColumnsAt limits.view (r.bodySlice input) w.plan.assignment.groups result.columns :=
  Proofs.Formats.Feather.V2.ByteView.Mixed.parsed_iff w sch fit result

/-- Pair witnessed schema metadata and original record slices under fresh limits. -/
theorem batch_iff (sch : SchemaBytes limits.observation.ipc s fs)
    (fit : Within limits.observation fs.length w.record.batch.rowCount) (result : MixedFlat.Observed) :
    MixedFlat.readBatch limits s (r.metadataSlice input) (r.bodySlice input) = .ok result ↔
      result.rowCount = w.record.batch.rowCount ∧
        ColumnsAt limits.view (r.bodySlice input) w.plan.assignment.groups result.columns :=
  Proofs.Formats.Feather.V2.ByteView.Mixed.batch_iff w sch fit result

/-- Read one framed record with running row and cell charges. View input,
individual value and output-byte limits apply per column. The caller
supplies the preceding row count. No footer or suffix is assumed. -/
theorem record_iff (sch : SchemaBytes limits.observation.ipc s fs)
    (before : Nat) (b : MixedFlat.Stream.Batch) :
    MixedFlat.Stream.readRecord limits input fs before r.offset r.metadataSize = .ok b ↔
      b.range = r ∧ Within limits.observation fs.length (before + w.record.batch.rowCount) ∧
      b.observed.rowCount = w.record.batch.rowCount ∧
      ColumnsAt limits.view (r.bodySlice input) w.plan.assignment.groups b.observed.columns :=
  Proofs.Formats.Feather.V2.ByteView.Mixed.record_iff w sch before b

end Silmaril.Formats.Feather.V2.ByteView.Mixed
