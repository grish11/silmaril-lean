module

public import Silmaril.Formats.Feather.V2.ByteView.File.Reader.Defs
public import Silmaril.Formats.Feather.V2.ByteView.Defs

/-! Independent [IPC footer and block](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/File.fbs#L26-L50)
witnesses for one BinaryView or Utf8View field. The index covers the contiguous records
up to the eight-byte EOS marker immediately before the footer. This profile
checks [schema and record order](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L1516-L1553)
within the singleton, uncompressed, little-endian V5 profile. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.ByteView.File

open Arrow.BinaryView.Schema (Field)
open Arrow hiding Field
open V1.FlatBuffers Temporal
open V1 (FBTable)
open Arrow.BinaryView

structure FooterAt (ipc : Limits) (s : KBytes) (ix : Index) where
  root : FBTable
  payload : FBTable
  first : Nat
  header : Metadata.RootAt ipc s root
  schemaRef : RefField s root 1 (some payload.start)
  layout : TableAt s payload
  schema : ByteView.SchemaAt ipc s payload ix.field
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

/-- Both original schemas independently bind to the same field name, view kind and nullability. -/
abbrev IndexAt (ipc : Limits) (input : KBytes) (ix : Index) := IndexLayout ipc input ix ix.field

/-- The frame ties the actual envelope, Message and padded body to the
original footer entry. It does not assert that any slot decoded. -/
abbrev Frame (ipc : Limits) (cap : Nat) (input : KBytes) (f : Field) (b : FileBlock) :=
  FrameAt ipc cap f.nullable input b.offset (b.metadataLength - 8) b.bodyLength

def Framed (ipc : Limits) (cap : Nat) (input : KBytes) (f : Field) (b : FileBlock) : Prop :=
  8 ≤ b.metadataLength ∧ Nonempty (Frame ipc cap input f b)

/-- Retain the exact original node, count address, ordered descriptors and
typed values. Nulls still require complete slot storage. -/
def BlockAt (ipc : Limits) (limits : Column.Limits) (input : KBytes) (f : Field)
    (b : FileBlock) (rec : Record) : Prop :=
  8 ≤ b.metadataLength ∧ ∃ w : Frame ipc limits.dataBuffers input f b, ∃ values,
    ValuesAt limits w.frame.metadata.node f.nullable w.frame.buffers f.kind values ∧
    rec = original b f w.frame.metadata values

def counts : (k : Schema.Kind) → Schema.Values k → Nat × Nat
  | .binary, xs => (xs.length, xs.countP Option.isNone)
  | .utf8, xs => (xs.length, xs.countP Option.isNone)

def rows (rs : List Record) : Nat := (rs.map (·.node.length)).sum

def output (rs : List Record) : Nat := (rs.map Record.output).sum

/-- Per-record admission and independent whole-file totals. No suffix or
aggregate premise is needed for an indexed read. -/
def Ordered (ipc : Limits) (limits : Column.Limits) (input : KBytes) (ix : Index)
    (out : Observed) : Prop :=
  out.field = ix.field ∧ List.Forall₂ (BlockAt ipc limits input ix.field) ix.blocks out.batches ∧
    rows out.batches ≤ limits.rows ∧ output out.batches ≤ limits.outputBytes

end Silmaril.Formats.Feather.V2.ByteView.File
