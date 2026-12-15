module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.Defs
public import Silmaril.Formats.Parquet.DictionaryChunk.V2.Snappy.Defs
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Snappy.Source.Defs

/-! Strict flat INT32 files with one Snappy dictionary per chunk and per-page
RLE_DICTIONARY or PLAIN data. No reader result is part of the witness. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Snappy

open Silmaril.Relational
open DictionaryChunk.V2.Snappy (ColumnWire Data Declared)
open DictionaryChunk.V2.Snappy.Scanner (Budget)

/-- Each physical ordinal supplies its own leading dictionary and nonempty V2
data chain. The row observation is specified one column at a time. -/
def GroupWire (limits : Limits) (bytes : Bytes) (footerStart : Nat) (fields : List FlatScan.Field)
    (g : Footer.RowGroup) (part : Rows fields) : Prop :=
  ∀ i : Fin fields.length, ∃ chunk span d blocks,
    g.columns[i.val]? = some chunk ∧
    ColumnWire limits.dictionary bytes footerStart fields[i.val] g.numRows.toNat
      chunk.metadata span d blocks ∧ Declared chunk.metadata d blocks ∧
    part.map (· i) = blocks.flatMap Data.slots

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
  chunks : ∀ g ∈ file.metadata.rowGroups, ∀ c ∈ g.columns,
    c.metadata.totalCompressedSize ≤ (cap.stored : Int) ∧ c.metadata.totalUncompressedSize ≤ (cap.expanded : Int)

/-- The ordered logical table. Requiredness is retained in the physical fields. -/
def File.denote : Scan.Observation String FlatInt32.Cell :=
  ⟨ToIpc.schema file.fields, file.parts.flatten⟩

open WholeFile.Ordered.Codec.V2Plain.Layout (Chunk FrameTotals Separate)

/-- Exact declarations for the actual frames in footer and column order.
Every page in one chunk is separate from every page in another. -/
def File.LayoutRead : Prop :=
  ∃ groups : List (List Chunk),
    List.Forall₂ (fun g ps => FrameTotals g ps ∧ List.Forall₂ (fun c p =>
      Page.columnSpan file.footer.start c.metadata = some p.span ∧
      Page.readChunk limits.dictionary.page file.bytes p.span = .ok p.frames ∧
      Layout.Accounted c.metadata p.frames) g.columns ps) file.metadata.rowGroups groups ∧
    groups.flatten.Pairwise (fun a b => Separate a.span b.span ∧
      ∀ f ∈ a.frames, ∀ h ∈ b.frames, f.payload.stop ≤ h.header.start ∨ h.payload.stop ≤ f.header.start)

end Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Snappy
