module

public import Silmaril.Formats.Feather.V2.ByteView.Mixed.Defs
public import Silmaril.Formats.Arrow.MixedFlat.File.Events.Defs

/-! Independent file evidence for the existing little-endian uncompressed mixed
IPC V5 reader. [File.fbs](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/File.fbs#L26-L50)
specifies the footer and Block words. The reader requires contiguous coverage
in footer order, through the [embedded EOS](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L1516-L1553).
The field list retains duplicate names, kind and declared nullability. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.ByteView.Mixed.File

open Arrow
open V1 (FBTable)
open V1.FlatBuffers Temporal

structure FooterAt (ipc : Limits) (s : KBytes) (footer : MixedFlat.FileFooter) where
  root : FBTable
  payload : FBTable
  first : Nat
  header : Metadata.RootAt ipc s root
  schemaRef : RefField s root 1 (some payload.start)
  layout : TableAt s payload
  schema : Mixed.SchemaAt ipc s payload footer.fields
  dictionaries : Metadata.EmptyVector s root 2 24
  vector : Metadata.VectorAt s root 3 24 8 first footer.blocks.length
  budget : footer.blocks.length ≤ ipc.batches
  entries : List.Forall₂ (fun i b => Metadata.BlockAt s (first + 24 * i) b)
    (List.range footer.blocks.length) footer.blocks

/-- Both original schemas before the equality, coverage and EOS checks. -/
structure Prefix (ipc : Limits) {input : KBytes} (span : FileReader.FooterSpan input)
    (footer : MixedFlat.FileFooter) (size : Nat) (embedded : List MixedFlat.Field) where
  leading : input.read 0 6 = FileReader.magic
  padding : input.read 6 2 = 0
  trailing : input.read (input.len - 6) 6 = FileReader.magic
  lengthWord : input.read (input.len - 10) 4 = span.length
  signedLength : span.length < 2^31
  original : FooterAt ipc (input.slice span.start span.length) footer
  envelope : EnvelopeWire ipc input.toList 8 (.metadata size)
  before : 16 + size + 8 ≤ span.start
  message : SchemaBytes ipc (input.slice 16 size) embedded

/-- The index carries BlocksFit for the entire original vector, including
the empty vector. Neither the index nor this witness visits a record payload. -/
structure IndexAt (ipc : Limits) {input : KBytes} (ix : MixedFlat.File.Index input) where
  source : Prefix ipc ix.span ix.footer ix.schemaSize ix.footer.fields
  marker : EnvelopeWire ipc input.toList (ix.span.start - 8) .eos

/-- In the modern framing profile the [writer](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/cpp/src/arrow/ipc/writer.cc#L1490-L1504)
records the offset before the continuation prefix. The [padded metadata length](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/cpp/src/arrow/ipc/message.cc#L604-L627)
includes its eight bytes. -/
def range (b : FileBlock) : MixedFlat.Stream.BatchRange :=
  ⟨b.offset, b.metadataLength - 8, b.bodyLength⟩

abbrev Frame (limits : MixedFlat.Limits) (input : KBytes) (fs : List MixedFlat.Field)
    (b : FileBlock) := Mixed.FrameAt limits input fs (range b)

/-- A converse fixes the original metadata and Plan. It needs neither
payload membership nor a row/cell budget premise. -/
def Framed (limits : MixedFlat.Limits) (input : KBytes) (fs : List MixedFlat.Field)
    (b : FileBlock) : Prop :=
  8 ≤ b.metadataLength ∧ Nonempty (Frame limits input fs b)

/-- The original per-field descriptor groups, nodes and counts belong
to the frame. Its columns must decode from exactly those groups. -/
def BlockAt (limits : MixedFlat.Limits) (input : KBytes) (fs : List MixedFlat.Field)
    (b : FileBlock) (out : MixedFlat.Observed) : Prop :=
  8 ≤ b.metadataLength ∧ ∃ w : Frame limits input fs b,
    Within limits.observation fs.length w.record.batch.rowCount ∧
    out.rowCount = w.record.batch.rowCount ∧
    ColumnsAt limits.view ((range b).bodySlice input) w.plan.assignment.groups out.columns

def rows (out : List MixedFlat.Observed) : Nat := (out.map MixedFlat.Observed.rowCount).sum

/-- Native observations in footer order, each checked under fresh limits. -/
def Native (limits : MixedFlat.Limits) {input : KBytes} (ix : MixedFlat.File.Index input)
    (out : List MixedFlat.Observed) : Prop :=
  List.Forall₂ (BlockAt limits input ix.footer.fields) ix.footer.blocks out

/-- The eager reader additionally checks running rows and cells after
decoding each candidate. View byte limits remain local to each column. -/
def Ordered (limits : MixedFlat.Limits) {input : KBytes} (ix : MixedFlat.File.Index input)
    (out : List MixedFlat.Observed) : Prop :=
  Native limits ix out ∧ Within limits.observation ix.footer.fields.length (rows out)

end Silmaril.Formats.Feather.V2.ByteView.Mixed.File
