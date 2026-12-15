module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.Defs
public import Silmaril.Formats.Parquet.FlatScan.Snappy.V2.Defs
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Source.Defs

/-! Independent original chunks for the four flat INT32 branches. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain

open Silmaril.Relational
open DictionaryChunk.V2.Snappy (Data)
open DictionaryChunk.V2.Snappy.Scanner (Budget)

inductive Chunk where
  | prior (chunk : Codec.Chunk)
  | snappyPlain (span : Footer.Span) (pages : List Data)

def Chunk.codec : Chunk → Int
  | .prior c => c.codec
  | .snappyPlain .. => 1

def Chunk.span : Chunk → Footer.Span
  | .prior c => c.span
  | .snappyPlain pos _ => pos

def Chunk.dictionaryOffset : Chunk → Option Int
  | .prior c => c.dictionaryOffset
  | .snappyPlain .. => none

def Chunk.dataStart : Chunk → Nat
  | .prior c => c.dataStart
  | .snappyPlain pos _ => pos.start

def Chunk.frames : Chunk → List Page.Frame
  | .prior c => c.frames
  | .snappyPlain _ bs => bs.map Data.frame

def Chunk.slots : Chunk → List (Option Int32)
  | .prior c => c.slots
  | .snappyPlain _ bs => bs.flatMap Data.slots

/-- Snappy branches include local used-tag and expanded-size checks.
V2 data pages keep their raw levels and flag-selected value suffix. -/
def Chunk.Wire (l : Limits) (s : Bytes) (footerStart : Nat) (field : FlatScan.Field) (rows : Nat)
    (m : Footer.ColumnMetadata) : Chunk → Prop
  | .prior c => c.Wire l s footerStart field rows m
  | .snappyPlain pos bs =>
    FlatScan.Snappy.V2.ColumnWire l.plain.groups l.plain.pages s footerStart field rows m pos bs ∧
      FlatScan.Snappy.V2.Declared m bs

/-- Each original leaf, in schema order, gives the corresponding column of the rows. -/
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

end Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain
