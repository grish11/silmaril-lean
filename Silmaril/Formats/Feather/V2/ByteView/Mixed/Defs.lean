module

public import Silmaril.Formats.Feather.V2.ByteView.Defs
public import Silmaril.Formats.Arrow.MixedFlat.Stream.Defs

/-! Original little-endian IPC V5 schema and uncompressed mixed record.
The supported leaves are signed Int32, BinaryView and Utf8View
([Schema.fbs](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L450-L477)).
Names need not be distinct. A nonempty count vector is required
when the schema includes a view. With no views the vector may be
absent or present and empty. The structural plan laws also apply
to other existing mixed kinds. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.ByteView.Mixed

open Arrow hiding Field
open V1 (FBTable)
open V1.FlatBuffers Temporal

inductive KindAt (s : KBytes) (t : FBTable) : Nat → MixedFlat.Kind → Prop where
  | int32 : Metadata.TypeAt s t 2 (.primitive .int32) → KindAt s t 2 (.primitive .int32)
  | view (k : BinaryView.Schema.Kind) : t.slots ≤ 0 → KindAt s t k.tag (.view k)

def FieldAt (s : KBytes) (pos : Nat) (f : MixedFlat.Field) : Prop :=
  ∃ tag, ∃ h : MapInt32.BranchAt s pos tag f.nullable 0 f.name, KindAt s h.payload tag f.kind

structure SchemaAt (ipc : Arrow.Limits) (s : KBytes) (t : FBTable) (fs : List MixedFlat.Field) where
  first : Nat
  shape : t.slots ≤ 4
  endian : ScalarField s t 0 2 0
  vector : Metadata.VectorAt s t 1 4 4 first fs.length
  budget : fs.length ≤ ipc.fields
  custom : Metadata.EmptyVector s t 2 4
  features : Metadata.EmptyVector s t 3 8
  fields : List.Forall₂ (fun i => FieldAt s (first + 4 * i)) (List.range fs.length) fs

def SchemaBytes (ipc : Arrow.Limits) (s : KBytes) (fs : List MixedFlat.Field) : Prop :=
  ∃ msg : Metadata.MessageAt ipc s 1 0, Nonempty (SchemaAt ipc s msg.payload fs)

/-- Vector extents are checked before reading individual counts, nodes or
descriptors. The row count and declared padded body length belong to this Message. -/
structure VectorsAt (ipc : Arrow.Limits) (s : KBytes) (fs : List MixedFlat.Field)
    (length rows buffers entries : Nat) where
  msg : Metadata.MessageAt ipc s 3 length
  shape : msg.payload.slots ≤ 5
  count : ScalarField s msg.payload 0 8 rows
  signed : rows < 2^63
  budget : rows ≤ ipc.rows
  fields : fs.length ≤ ipc.fields
  nodes : Nat
  regions : Nat
  first : Nat
  nodeVector : Metadata.VectorAt s msg.payload 1 16 8 nodes fs.length
  bufferVector : Metadata.VectorAt s msg.payload 2 16 8 regions buffers
  compression : FieldAbsent s msg.payload 3
  variadic : Metadata.VectorAt s msg.payload 4 8 8 first entries

/-- [Message.fbs](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Message.fbs#L104-L119)
assigns one signed LE64 word to each view in field order, including
a stored zero for no data regions. Int32 consumes no count. -/
def CountsAt (s : KBytes) (first cap : Nat) (counts : List Nat) : Prop :=
  List.Forall₂ (fun i n => Metadata.LongAt s (first + 8 * i) n ∧ n ≤ cap)
    (List.range counts.length) counts

structure MetadataAt (limits : MixedFlat.Limits) (s : KBytes) (fs : List MixedFlat.Field)
    (m : MixedFlat.Metadata) extends VectorsAt limits.observation.ipc s fs m.bodyLength
      m.batch.rowCount m.batch.buffers.length m.counts.length where
  cardinality : m.counts.length = fs.countP (·.kind.isView)
  words : CountsAt s first limits.view.dataBuffers m.counts
  total : m.counts.sum ≤ limits.totalDataBuffers
  width : m.batch.buffers.length = (fs.map (·.kind.baseBuffers)).sum + m.counts.sum
  nodeWords : List.Forall₂ (fun i (n : FieldNode) =>
    Metadata.LongAt s (nodes + 16 * i) n.length ∧ Metadata.LongAt s (nodes + 16 * i + 8) n.nullCount)
      (List.range fs.length) m.batch.nodes
  descriptors : List.Forall₂ (fun i => RegionAt s (regions + 16 * i))
    (List.range m.batch.buffers.length) m.batch.buffers

def viewBuffers (body : KBytes) (validity views : Buffer) (data : List Buffer) : BinaryView.Column.Buffers :=
  ⟨Body.sliceBuffer body validity, ⟨Body.sliceBuffer body views, data.toArray.map (Body.sliceBuffer body)⟩⟩

/-- Only the group's own descriptor subsequence can supply its values.
The primitive law checks complete signed words even under a cleared bit. -/
def GroupAt (limits : BinaryView.Column.Limits) (body : KBytes) {rows : Nat}
    (g : MixedFlat.Group rows) (column : MixedFlat.Column) : Prop :=
  match g.field.kind, g.buffers, column with
  | .primitive .int32, [v,d], .primitive xs =>
      Body.ColumnWire g.node (.int32 (Body.sliceBuffer body v) (Body.sliceBuffer body d)) xs
  | .view .binary, v :: d :: data, .binaryView xs =>
      ValuesAt limits g.node g.field.nullable (viewBuffers body v d data) .binary xs
  | .view .utf8, v :: d :: data, .utf8View xs =>
      ValuesAt limits g.node g.field.nullable (viewBuffers body v d data) .utf8 xs
  | _, _, _ => False

def ColumnsAt (limits : BinaryView.Column.Limits) (body : KBytes) {rows : Nat}
    (gs : List (MixedFlat.Group rows)) (cols : List (MixedFlat.Field × MixedFlat.Column)) : Prop :=
  List.Forall₂ (fun g c => c.1 = g.field ∧ GroupAt limits body g c.2) gs cols

/-- The existing Plan binds ordered, disjoint body regions and reconstructs
all four original lists. Record and column caps stay separate. -/
structure FrameAt (limits : MixedFlat.Limits) (input : KBytes) (fs : List MixedFlat.Field)
    (range : MixedFlat.Stream.BatchRange) where
  source : input.wf = true
  envelope : Arrow.EnvelopeWire limits.observation.ipc input.toList range.offset (.metadata range.metadataSize)
  aligned : range.bodyStart % 8 = 0
  padded : range.bodyLength % 8 = 0
  inside : range.next ≤ input.len
  bound : range.bodyLength ≤ limits.observation.ipc.bodyBytes
  record : MixedFlat.Metadata
  metadata : MetadataAt limits (range.metadataSlice input) fs record
  plan : MixedFlat.Plan fs record (range.bodySlice input)

def Within (limits : Arrow.ObservationLimits) (width rows : Nat) : Prop :=
  rows ≤ limits.totalRows ∧ width * rows ≤ limits.totalCells

end Silmaril.Formats.Feather.V2.ByteView.Mixed
