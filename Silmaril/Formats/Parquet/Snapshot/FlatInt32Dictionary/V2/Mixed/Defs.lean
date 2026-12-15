module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fallback.Defs

/-! The choice of a flat codec-0 INT32 chunk's witness follows the
original dictionary offset. It may differ at every group and leaf. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed

open Silmaril.Relational
open DictionaryChunk.V2.Fallback (PlainBlock Data ColumnWire)

/-- The first V2 data header starts the chunk. The two encoding-list
conditions and the additional page cap belong to the PLAIN scanner. -/
structure PlainWire (l : FlatInt32.Limits) (s : Bytes) (footerStart : Nat) (field : FlatScan.Field)
    (rows : Nat) (m : Footer.ColumnMetadata) (span : Footer.Span) (bs : List PlainBlock) : Prop where
  path : m.pathInSchema = [field.name]
  physical : m.physicalType = .int32
  codec : m.codec = 0
  count : m.numValues = (rows : Int)
  noDictionary : m.dictionaryPageOffset = none
  noIndex : m.indexPageOffset = none
  start : 4 ≤ span.start
  positive : span.start < span.stop
  stop : span.stop ≤ footerStart
  stored : m.totalCompressedSize = (span.stop : Int) - span.start
  firstData : m.dataPageOffset = (span.start : Int)
  allowed : ∀ code ∈ m.encodings, code = 0 ∨ code = 3
  plain : rows ≠ 0 → 0 ∈ m.encodings
  frames : Page.HeaderWire.ChunkFrames l.groups.page s span (bs.map PlainBlock.frame)
  data : ∀ b ∈ bs, b.Wire s field.layout
  total : (bs.flatMap PlainBlock.slots).length = rows
  rowLimit : rows ≤ l.groups.maxRows
  dataLimits : ∀ b ∈ bs, b.Fits { scalar := l.pages } ∧ b.size ≤ l.groups.maxPageBytes

/-- A dictionary lives only in its own chunk. A PLAIN page inside
that chunk does not change the choice of scanner. -/
inductive Chunk where
  | plain (span : Footer.Span) (blocks : List PlainBlock)
  | dictionary (span : Footer.Span) (entries : DictionaryChunk.Dictionary) (blocks : List Data)

def Chunk.span : Chunk → Footer.Span
  | .plain pos _ | .dictionary pos _ _ => pos

def Chunk.dictionaryOffset : Chunk → Option Int
  | .plain _ _ => none
  | .dictionary pos _ _ => some pos.start

def Chunk.dataStart : Chunk → Nat
  | .plain pos _ => pos.start
  | .dictionary _ d _ => d.frame.payload.stop

def Chunk.framing (l : Limits) : Chunk → Page.Limits
  | .plain _ _ => l.plain.groups.page
  | .dictionary _ _ _ => l.dictionary.page

def Chunk.frames : Chunk → List Page.Frame
  | .plain _ bs => bs.map PlainBlock.frame
  | .dictionary _ d bs => d.frame :: bs.map Data.frame

def Chunk.slots : Chunk → List (Option Int32)
  | .plain _ bs => bs.flatMap PlainBlock.slots
  | .dictionary _ _ bs => bs.flatMap Data.slots

def Chunk.Wire (l : Limits) (s : Bytes) (footerStart : Nat) (field : FlatScan.Field) (rows : Nat)
    (m : Footer.ColumnMetadata) : Chunk → Prop
  | .plain pos bs => PlainWire l.plain s footerStart field rows m pos bs
  | .dictionary pos d bs => ColumnWire l.dictionary s footerStart field rows m pos d bs

/-- Every physical position is bound before logical filtering or projection. -/
def GroupWire (limits : Limits) (bytes : Bytes) (footerStart : Nat) (fields : List FlatScan.Field)
    (g : Footer.RowGroup) (part : Rows fields) : Prop :=
  ∀ i : Fin fields.length, ∃ column, ∃ chunk : Chunk,
    g.columns[i.val]? = some column ∧
    chunk.Wire limits bytes footerStart fields[i.val] g.numRows.toNat column.metadata ∧
    part.map (· i) = chunk.slots

/-- Exact footer bytes, ordered fields, and one independent row list per
original footer group. No checked snapshot or parser result is supplied. -/
structure File (limits : Limits) where
  bytes : Bytes
  footer : Footer.Span
  metadata : Footer.Metadata
  framed : Footer.Framed limits.plain.snapshot.footer.maxFooterBytes bytes footer
  wire : Footer.Wire.Int32MetadataWire
    ⟨Footer.fileBytes bytes footer.start footer.stop, limits.plain.snapshot.footer.compact,
      limits.plain.snapshot.footer.varintMode⟩ 0 (Footer.footerLength bytes) metadata
  valid : Footer.FlatInt32Valid footer.start limits.plain.snapshot.maxSchemaDepth metadata
  root : String
  fields : List FlatScan.Field
  shape : metadata.schema = schemaElements root fields
  parts : List (Rows fields)
  ordered : List.Forall₂ (GroupWire limits bytes footer.start fields) metadata.rowGroups parts

variable {limits : Limits} (file : File limits)

/-- Additional budgets of the file binder and group reader. -/
structure File.Fits : Prop where
  bytes : file.bytes.length ≤ limits.maxFileBytes
  columns : file.fields.length ≤ limits.plain.groups.maxColumns
  groups : file.metadata.rowGroups.length ≤ limits.maxGroups
  rows : file.metadata.numRows.toNat ≤ limits.maxFileRows
  cells : file.metadata.numRows.toNat * file.fields.length ≤ limits.maxFileCells
  group : ∀ g ∈ file.metadata.rowGroups, g.numRows.toNat ≤ limits.plain.groups.maxRows ∧
    g.numRows.toNat * file.fields.length ≤ limits.plain.groups.maxCells

/-- The source's logical schema retains names. The physical descriptor also
retains requiredness via `file.fields.map ToIpc.ipcField`. -/
def File.denote : Scan.Observation String FlatInt32.Cell :=
  ⟨ToIpc.schema file.fields, file.parts.flatten⟩

end Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed
