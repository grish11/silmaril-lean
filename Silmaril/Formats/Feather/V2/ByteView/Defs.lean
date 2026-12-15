module

public import Silmaril.Formats.Arrow.BinaryView.Stream.Defs
public import Silmaril.Formats.Feather.V2.MapInt32.Defs

/-! Original [BinaryView and Utf8View](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L188-L206)
schema and uncompressed IPC V5 record for the existing singleton reader.
The [type tags](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L450-L477)
are 23 and 24. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.ByteView

open Arrow hiding Field
open Arrow.BinaryView (BatchMetadata)
open Arrow.BinaryView.Schema (Field)
open V1.FlatBuffers Temporal
open V1 (FBTable)

structure SchemaAt (ipc : Limits) (s : KBytes) (t : FBTable) (f : Field) where
  first : Nat
  shape : t.slots ≤ 4
  endian : ScalarField s t 0 2 0
  vector : Metadata.VectorAt s t 1 4 4 first 1
  budget : 1 ≤ ipc.fields
  custom : Metadata.EmptyVector s t 2 4
  features : Metadata.EmptyVector s t 3 8
  field : MapInt32.BranchAt s first f.kind.tag f.nullable 0 f.name
  empty : field.payload.slots ≤ 0

def SchemaBytes (ipc : Limits) (s : KBytes) (f : Field) : Prop :=
  ∃ msg : Metadata.MessageAt ipc s 1 0, Nonempty (SchemaAt ipc s msg.payload f)

/-- One [variadic count](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Message.fbs#L104-L119)
even when there are no data buffers. Keep the vector bounds independent
of the count word and the individual descriptors. -/
structure VectorsAt (ipc : Limits) (s : KBytes) (length rows buffers first : Nat) where
  msg : Metadata.MessageAt ipc s 3 length
  shape : msg.payload.slots ≤ 5
  count : ScalarField s msg.payload 0 8 rows
  signed : rows < 2^63
  budget : rows ≤ ipc.rows
  fields : 1 ≤ ipc.fields
  nodes : Nat
  regions : Nat
  nodeVector : Metadata.VectorAt s msg.payload 1 16 8 nodes 1
  bufferVector : Metadata.VectorAt s msg.payload 2 16 8 regions buffers
  compression : FieldAbsent s msg.payload 3
  variadic : Metadata.VectorAt s msg.payload 4 8 8 first 1

def RegionAt (s : KBytes) (pos : Nat) (b : Buffer) : Prop :=
  Metadata.LongAt s pos b.offset ∧ Metadata.LongAt s (pos + 8) b.length

/-- BatchMetadata itself binds the signed LE64 count word and its cap.
Here its address and every ordered descriptor are tied to the vectors. -/
structure MetadataAt (ipc : Limits) {s : KBytes} {cap : Nat} (m : BatchMetadata s cap)
    extends VectorsAt ipc s m.bodyLength m.rowCount (2 + m.dataCount) m.countOffset where
  node : Metadata.LongAt s nodes m.node.length ∧ Metadata.LongAt s (nodes + 8) m.node.nullCount
  validity : RegionAt s regions m.validity
  views : RegionAt s (regions + 16) m.views
  data : ∀ i : Fin m.dataCount, RegionAt s (regions + 16 * (2 + i.val)) m.data[i.val]

/-- The existing Frame asserts ordered, eight-byte aligned regions inside
the padded body and equal node and record lengths. No parsing premise. -/
structure FrameAt (ipc : Limits) (cap : Nat) (nullable : Bool)
    (input : KBytes) (offset size length : Nat) where
  source : input.wf = true
  envelope : EnvelopeWire ipc input.toList offset (.metadata size)
  aligned : (offset + 8 + size) % 8 = 0
  inside : offset + 8 + size + length ≤ input.len
  bound : length ≤ ipc.bodyBytes
  frame : BinaryView.Batch.Frame (input.slice (offset + 8) size)
    (input.slice (offset + 8 + size) length) cap
  metadata : MetadataAt ipc frame.metadata
  nulls : frame.metadata.node.nullCount ≤ frame.metadata.rowCount
  required : nullable = true ∨ frame.metadata.node.nullCount = 0

/-- Compare original bytes to the UTF-8 encoding of the claimed string. -/
def TextSlot (bytes : Option KBytes) (text : Option String) : Prop :=
  bytes.map KBytes.toByteArray = text.map String.toByteArray

/-- The shared [16-byte slot law](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L482-L524)
requires complete storage even at nulls. Only present slots interpret
inline padding or a long reference and its four-byte prefix. -/
def ValuesAt (limits : BinaryView.Column.Limits) (node : FieldNode) (nullable : Bool)
    (buffers : BinaryView.Column.Buffers) :
    (kind : BinaryView.Schema.Kind) → BinaryView.Schema.Values kind → Prop
  | .binary, xs => BinaryView.Column.Wire limits node nullable buffers xs
  | .utf8, texts => ∃ xs, BinaryView.Column.Wire limits node nullable buffers xs ∧
      List.Forall₂ TextSlot xs texts

end Silmaril.Formats.Feather.V2.ByteView
