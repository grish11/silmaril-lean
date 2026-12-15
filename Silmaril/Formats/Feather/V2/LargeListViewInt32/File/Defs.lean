module

public import Silmaril.Formats.Feather.V2.LargeListViewInt32.File.Reader.Defs
public import Silmaril.Formats.Feather.V2.LargeListViewInt32.Defs
public import Silmaril.Formats.Feather.V2.ListViewInt32.File.Defs

/-! Independent [IPC footer and block](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/File.fbs#L26-L50)
witnesses for one nullable LargeListView<Int32> field. The index covers the contiguous records
up to the eight-byte EOS marker immediately before the footer. This profile
checks [schema and record order](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L1516-L1553)
with both schema copies restricted to tag 26. The range words are signed LE64. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.LargeListViewInt32.File

open V2.ListViewInt32 (Layout FrameAt visible)
open Arrow hiding Field
open V1.FlatBuffers Temporal
open V1 (FBTable)
open Arrow.ListInt32 hiding Field

structure FooterAt (ipc : Limits) (s : KBytes) (ix : Index) where
  root : FBTable
  payload : FBTable
  first : Nat
  header : Metadata.RootAt ipc s root
  schemaRef : RefField s root 1 (some payload.start)
  layout : TableAt s payload
  schema : LargeListViewInt32.SchemaAt ipc s payload ix.field
  dictionaries : Metadata.EmptyVector s root 2 24
  vector : Metadata.VectorAt s root 3 24 8 first ix.blocks.length
  budget : ix.blocks.length ≤ ipc.batches
  entries : List.Forall₂ (fun i b => Metadata.BlockAt s (first + 24 * i) b)
    (List.range ix.blocks.length) ix.blocks

/-- Original file envelope, footer and embedded schema prefix. -/
structure IndexPrefix (ipc : Limits) (input : KBytes) (ix : Index) where
  span : FileReader.FooterSpan input
  leading : input.read 0 6 = FileReader.magic
  padding : input.read 6 2 = 0
  trailing : input.read (input.len - 6) 6 = FileReader.magic
  lengthWord : input.read (input.len - 10) 4 = span.length
  signedLength : span.length < 2^31
  footer : FooterAt ipc (input.slice span.start span.length) ix
  schemaSize : Nat
  schemaPrefix : EnvelopeWire ipc input.toList 8 (.metadata schemaSize)

/-- Complete framing and independently bound schemas, before comparing fields. -/
structure IndexLayout (ipc : Limits) (input : KBytes) (ix : Index) (embedded : Field)
    extends IndexPrefix ipc input ix where
  message : SchemaBytes ipc (input.slice 16 schemaSize) embedded
  fits : FileReader.BlocksFit span.start (16 + schemaSize) ix.blocks
  marker : EnvelopeWire ipc input.toList (span.start - 8) .eos

/-- Both original schemas independently bind to the same named LargeListView and child. -/
abbrev IndexAt (ipc : Limits) (input : KBytes) (ix : Index) := IndexLayout ipc input ix ix.field

/-- One original block. The independent frame checks the V5 metadata
and the padded source extent. RowsAt binds both original range arrays,
child words and logical lists. View indices are local to this record. -/
def BlockAt (ipc : Limits) (f : Field) (input : KBytes) (b : FileBlock) (batch : Batch) : Prop :=
  batch.field = f ∧ batch.offset = b.offset ∧
  8 + batch.metadataSize = b.metadataLength ∧ batch.bodyLength = b.bodyLength ∧
  ∃ layout : Layout,
    Nonempty (FrameAt { ipc := ipc } input b.offset batch.metadataSize b.bodyLength layout) ∧
    batch.childCount = layout.child.length ∧
    RowsAt layout (input.slice (b.offset + b.metadataLength) b.bodyLength) batch.decoded

def parents (bs : List Batch) : Nat := (bs.map fun b => b.decoded.rows.length).sum

/-- Count every child slot, including unused and masked words. -/
def children (bs : List Batch) : Nat := (bs.map Batch.childCount).sum

/-- Count the visible elements with multiplicity across all records. -/
def copies (bs : List Batch) : Nat := (bs.map fun b => visible b.decoded.views).sum

export V2.ListViewInt32.File (Within)

end Silmaril.Formats.Feather.V2.LargeListViewInt32.File
