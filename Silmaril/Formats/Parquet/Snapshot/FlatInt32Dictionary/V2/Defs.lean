module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.ToIpc.Defs
public import Silmaril.Formats.Parquet.DictionaryChunk.V2.Defs
public import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Defs
public import Silmaril.Formats.Parquet.Footer.Validation.FlatInt32.Defs
public import Batteries.Data.List.Basic

/-! A strict, independent file witness for the opt-in dictionary INT32 reader. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2

open Silmaril.Relational

/-- The root has no repetition field. Leaf ordinal i is at schema position i + 1. -/
def schemaElements (root : String) (fields : List FlatScan.Field) : List Footer.SchemaElement :=
  ⟨none, none, none, root, some fields.length⟩ :: fields.map fun f =>
    ⟨some .int32, none, some (if f.layout = .required then .required else .optional), f.name, none⟩

abbrev Rows (fields : List FlatScan.Field) := Reader.RowGroup (ToIpc.schema fields) FlatInt32.Cell

/-- Each physical ordinal supplies its own leading dictionary and nonempty V2
data chain. The row observation is specified one column at a time. -/
def GroupWire (limits : Limits) (bytes : Bytes) (footerStart : Nat) (fields : List FlatScan.Field)
    (g : Footer.RowGroup) (part : Rows fields) : Prop :=
  ∀ i : Fin fields.length, ∃ chunk span d blocks,
    g.columns[i.val]? = some chunk ∧
    DictionaryChunk.V2.ColumnWire limits.dictionary bytes footerStart fields[i.val] g.numRows.toNat
      chunk.metadata span d blocks ∧
    part.map (· i) = blocks.flatMap DictionaryChunk.V2.Block.slots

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

end Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2
