module

public import Silmaril.Formats.Feather.V2.Recursive.Rows.Defs
public import Silmaril.Formats.Arrow.FileReader.Defs

/-! Original-position evidence for the signed recursive IPC profile.
No leading envelope is required to decode a record with a known schema.
The optional file witness binds both schema copies and the original index. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Recursive.Position

open Arrow (RecordBatch FileBlock)
open Arrow.RecursiveSchema.Batch (Limits Frame FieldLayout Cursor Semantics.Observation)
open V1 (FBTable)
open V1.FlatBuffers
open Temporal

/-- Structural ownership of one uncompressed record on the original
carrier. The physical slot cursor starts from zero for this frame. -/
structure RecordAt (limits : Limits) (schema : Arrow.RecursiveSchema.Schema) (input : KBytes) (off : Nat) where
  size : Nat
  record : RecordBatch
  len : Nat
  frame : Batch.FrameAt limits.schema.ipc input off size record len
  layouts : List FieldLayout
  stop : Cursor
  complete : Batch.Complete record (Batch.bodySlice input off size len) limits schema layouts stop

variable {limits : Limits} {schema : Arrow.RecursiveSchema.Schema} {input : KBytes} {off : Nat}

def RecordAt.body (w : RecordAt limits schema input off) : KBytes :=
  Batch.bodySlice input off w.size w.len

def RecordAt.Physical (w : RecordAt limits schema input off) (p : Semantics.Observation) : Prop :=
  p.rowCount = w.record.rowCount ∧
  Arrow.RecursiveSchema.Batch.Semantics.ColumnsWire w.body (Array.replicate w.record.rowCount true)
    schema.fields w.layouts p.columns

def RecordAt.Matches (w : RecordAt limits schema input off) (f : Frame limits schema input off) : Prop :=
  f.metadataSize = w.size ∧ f.header = Batch.header w.frame.metadata ∧ f.body = w.body ∧
    f.layout.fields.layouts = w.layouts ∧ f.layout.fields.next = w.stop ∧ f.next = off + 8 + w.size + w.len

/-- In the modern writer profile the Block starts at the continuation
prefix. Padded metadata length includes that prefix. Match both lengths. -/
def Extents {b : FileBlock} (w : RecordAt limits schema input b.offset) : Prop :=
  8 + w.size = b.metadataLength ∧ w.len = b.bodyLength

/-- [Footer and Block](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/File.fbs#L26-L50).
Word positions are relative to the original footer slice. -/
structure FooterAt (ipc : Arrow.Limits) (s : KBytes) (schema : Arrow.RecursiveSchema.Schema)
    (depth used : Nat) (blocks : List FileBlock) where
  root : FBTable
  payload : FBTable
  first : Nat
  header : Metadata.RootAt ipc s root
  schemaRef : RefField s root 1 (some payload.start)
  layout : TableAt s payload
  fields : Schema.SchemaAt s payload schema depth used
  dictionaries : Metadata.EmptyVector s root 2 24
  vector : Metadata.VectorAt s root 3 24 8 first blocks.length
  budget : blocks.length ≤ ipc.batches
  entries : List.Forall₂ (fun i b => Metadata.BlockAt s (first + 24 * i) b)
    (List.range blocks.length) blocks

/-- Declarative file geometry. Both V5 schemas have the same ordered
declarations, including optional names and nullability. The native
contiguous coverage condition is stronger than the [recommended footer order](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L1516-L1553).
No record payload or executable recursive index check is assumed. -/
structure IndexAt (lim : Arrow.RecursiveSchema.Limits) (input : KBytes)
    (schema : Arrow.RecursiveSchema.Schema) (blocks : List FileBlock) where
  span : Arrow.FileReader.FooterSpan input
  leading : input.read 0 6 = Arrow.FileReader.magic
  padding : input.read 6 2 = 0
  trailing : input.read (input.len - 6) 6 = Arrow.FileReader.magic
  lengthWord : input.read (input.len - 10) 4 = span.length
  signedLength : span.length < 2^31
  size : Nat
  depth : Nat
  used : Nat
  depthBound : depth ≤ lim.depth
  fieldBound : used ≤ lim.ipc.fields
  arity : Schema.Arity schema.fields
  envelope : Arrow.EnvelopeWire lim.ipc input.toList 8 (.metadata size)
  message : Schema.MessageAt lim.ipc (input.slice 16 size) schema depth used
  footer : FooterAt lim.ipc (input.slice span.start span.length) schema depth used blocks
  fits : Arrow.FileReader.BlocksFit span.start (16 + size) blocks
  marker : Arrow.EnvelopeWire lim.ipc input.toList (span.start - 8) .eos

end Silmaril.Formats.Feather.V2.Recursive.Position
