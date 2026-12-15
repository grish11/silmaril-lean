module

public import Silmaril.Formats.Feather.V2.MapInt32.File.Reader.Defs
public import Silmaril.Formats.Feather.V2.MapInt32.Defs
public import Silmaril.Formats.Feather.V2.ListInt32.File.Defs

/-! Independent [IPC footer and block](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/File.fbs)
witnesses for little-endian nullable Map of required Int32 keys and nullable Int32 values.
Both schemas retain all four names and the sorting declaration. The index covers the original contiguous
blocks up to the eight-byte pre-footer marker. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.MapInt32.File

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
  schema : MapInt32.SchemaAt ipc s payload ix.field
  dictionaries : Metadata.EmptyVector s root 2 24
  vector : Metadata.VectorAt s root 3 24 8 first ix.blocks.length
  budget : ix.blocks.length ≤ ipc.batches
  entries : List.Forall₂ (fun i b => Metadata.BlockAt s (first + 24 * i) b)
    (List.range ix.blocks.length) ix.blocks

/-- Global framing and contiguous coverage, without any record parse. -/
structure IndexLayout (ipc : Limits) (input : KBytes) (ix : Index) (embedded : Field) where
  span : FileReader.FooterSpan input
  leading : input.read 0 6 = FileReader.magic
  padding : input.read 6 2 = 0
  trailing : input.read (input.len - 6) 6 = FileReader.magic
  lengthWord : input.read (input.len - 10) 4 = span.length
  signedLength : span.length < 2^31
  footer : FooterAt ipc (input.slice span.start span.length) ix
  schemaSize : Nat
  schemaPrefix : EnvelopeWire ipc input.toList 8 (.metadata schemaSize)
  message : SchemaBytes ipc (input.slice 16 schemaSize) embedded
  fits : FileReader.BlocksFit span.start (16 + schemaSize) ix.blocks
  marker : EnvelopeWire ipc input.toList (span.start - 8) .eos

/-- Both original schemas independently bind to the same normalized Map field. -/
abbrev IndexAt (ipc : Limits) (input : KBytes) (ix : Index) := IndexLayout ipc input ix ix.field

/-- One original block. The independent frame checks the V5 metadata
and the padded source extent. RowsAt binds four nodes and seven
descriptors, including key and value storage beneath both masks. -/
def BlockAt (ipc : Limits) (f : Field) (input : KBytes) (b : FileBlock) (batch : Batch) : Prop :=
  batch.field = f ∧ batch.offset = b.offset ∧
  8 + batch.metadataSize = b.metadataLength ∧ batch.bodyLength = b.bodyLength ∧
  ∃ layout : Layout,
    Nonempty (FrameAt { ipc := ipc } input b.offset batch.metadataSize b.bodyLength layout) ∧
    batch.entryCount = layout.entries.length ∧
    RowsAt layout (input.slice (b.offset + b.metadataLength) b.bodyLength) batch.rows

def parents (bs : List Batch) : Nat := (bs.map fun b => b.rows.length).sum

/-- Includes entries hidden by a null map, each with full key and value storage. -/
def entries (bs : List Batch) : Nat := (bs.map Batch.entryCount).sum

end Silmaril.Formats.Feather.V2.MapInt32.File
