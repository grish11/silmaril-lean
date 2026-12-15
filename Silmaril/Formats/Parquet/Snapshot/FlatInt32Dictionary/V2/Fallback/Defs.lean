module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Defs
public import Silmaril.Formats.Parquet.DictionaryChunk.V2.Fallback.Defs

/-! Strict flat INT32 files with one dictionary per chunk and per-page
RLE_DICTIONARY or PLAIN data. No reader result is part of the witness. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fallback

open Silmaril.Relational
open DictionaryChunk.V2.Fallback (ColumnWire Data)

/-- Each physical ordinal supplies its own leading dictionary and nonempty V2
data chain. The row observation is specified one column at a time. -/
def GroupWire (limits : Limits) (bytes : Bytes) (footerStart : Nat) (fields : List FlatScan.Field)
    (g : Footer.RowGroup) (part : Rows fields) : Prop :=
  ∀ i : Fin fields.length, ∃ chunk span d blocks,
    g.columns[i.val]? = some chunk ∧
    ColumnWire limits.dictionary bytes footerStart fields[i.val] g.numRows.toNat
      chunk.metadata span d blocks ∧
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

end Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fallback
