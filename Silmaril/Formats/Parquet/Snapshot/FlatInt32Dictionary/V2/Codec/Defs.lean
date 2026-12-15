module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Layout.Defs
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Snappy.Defs
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.Source.Defs

/-! Independent flat V2 INT32 chunks. Codec and offset determine the
branch at each position, before any decoding. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec

open Silmaril.Relational
open DictionaryChunk.V2.Snappy (ColumnWire Data Declared)
open DictionaryChunk.V2.Snappy.Scanner (Budget)

inductive Chunk where
  | uncompressed (chunk : Mixed.Chunk)
  | snappy (span : Footer.Span) (dictionary : DictionaryChunk.Dictionary) (pages : List Data)

def Chunk.codec : Chunk → Int
  | .uncompressed _ => 0
  | .snappy .. => 1

def Chunk.span : Chunk → Footer.Span
  | .uncompressed c => c.span
  | .snappy pos .. => pos

def Chunk.dictionaryOffset : Chunk → Option Int
  | .uncompressed c => c.dictionaryOffset
  | .snappy pos .. => some pos.start

def Chunk.dataStart : Chunk → Nat
  | .uncompressed c => c.dataStart
  | .snappy _ d _ => d.frame.payload.stop

def Chunk.frames : Chunk → List Page.Frame
  | .uncompressed c => c.frames
  | .snappy _ d bs => d.frame :: bs.map Data.frame

def Chunk.slots : Chunk → List (Option Int32)
  | .uncompressed c => c.slots
  | .snappy _ _ bs => bs.flatMap Data.slots

/-- The Snappy scanner checks encoding inclusion and both byte totals.
Full codec-0 declaration coverage and expanded sizes belong to layout. -/
def Chunk.Wire (l : Limits) (s : Bytes) (start : Nat) (field : FlatScan.Field) (rows : Nat)
    (m : Footer.ColumnMetadata) : Chunk → Prop
  | .uncompressed c => c.Wire l s start field rows m
  | .snappy pos d bs => ColumnWire l.dictionary s start field rows m pos d bs ∧ Declared m d bs

/-- Header-inclusive caps of the Snappy branch only. -/
def WithinBudget (cap : Budget) (m : Footer.ColumnMetadata) : Prop :=
  m.codec = 1 → m.totalCompressedSize ≤ (cap.stored : Int) ∧ m.totalUncompressedSize ≤ (cap.expanded : Int)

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
structure File.Fits (cap : Budget) : Prop where
  bytes : file.bytes.length ≤ limits.maxFileBytes
  columns : file.fields.length ≤ limits.plain.groups.maxColumns
  groups : file.metadata.rowGroups.length ≤ limits.maxGroups
  rows : file.metadata.numRows.toNat ≤ limits.maxFileRows
  cells : file.metadata.numRows.toNat * file.fields.length ≤ limits.maxFileCells
  group : ∀ g ∈ file.metadata.rowGroups, g.numRows.toNat ≤ limits.plain.groups.maxRows ∧
    g.numRows.toNat * file.fields.length ≤ limits.plain.groups.maxCells
  chunks : ∀ g ∈ file.metadata.rowGroups, ∀ c ∈ g.columns, WithinBudget cap c.metadata

/-- The ordered logical table. Requiredness is retained in the physical fields. -/
def File.denote : Scan.Observation String FlatInt32.Cell :=
  ⟨ToIpc.schema file.fields, file.parts.flatten⟩

open WholeFile.Ordered.Codec.V2Plain.Layout (GroupTotals DisjointChunks FrameTotals Separate)

/-- Extra codec-0 declarations and file-wide layout restrictions.
Separation is a local-file condition with no physical ordering rule. -/
structure File.LocalLayout : Prop where
  columns : ∀ g ∈ file.metadata.rowGroups, ∀ (i : Fin file.fields.length) c,
    g.columns[i.val]? = some c → ∀ chunk : Mixed.Chunk,
      chunk.Wire limits file.bytes file.footer.start file.fields[i.val] g.numRows.toNat c.metadata →
      Mixed.Layout.Declared file.fields[i.val].layout g.numRows.toNat chunk c.metadata
  groups : ∀ g ∈ file.metadata.rowGroups, GroupTotals g
  separate : DisjointChunks file.footer.start file.metadata.rowGroups

/-- Compare with the frames read using each original column's own scanner
budget. Separation covers entire page extents, including headers. -/
def File.LayoutRead : Prop :=
  ∃ groups : List (List WholeFile.Ordered.Codec.V2Plain.Layout.Chunk),
    List.Forall₂ (fun g ps => FrameTotals g ps ∧ List.Forall₂ (fun c p =>
      Page.columnSpan file.footer.start c.metadata = some p.span ∧
      Page.readChunk (Mixed.Layout.framing limits c.metadata) file.bytes p.span = .ok p.frames ∧
      V2.Layout.Accounted c.metadata p.frames) g.columns ps) file.metadata.rowGroups groups ∧
    groups.flatten.Pairwise (fun a b => Separate a.span b.span ∧
      ∀ f ∈ a.frames, ∀ h ∈ b.frames, f.payload.stop ≤ h.header.start ∨ h.payload.stop ≤ f.header.start)

end Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec
