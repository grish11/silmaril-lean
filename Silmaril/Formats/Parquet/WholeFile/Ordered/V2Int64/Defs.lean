module

public import Silmaril.Formats.Parquet.DeltaPage.V2Packed.Defs
public import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Defs
public import Silmaril.Formats.Parquet.Footer.Validation.FlatInt32.Defs
public import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Column.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.Reader.Defs

/-! An opt-in instantiation of the checked snapshot and flat column readers.
The requested schema describes every original leaf. No projection or IPC. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64

open Silmaril.Relational
open Int32ByteArrayGroup.V2Plain (dataSpan)

abbrev Schema := Scan.Schema String FlatColumn.Layout
abbrev Cell (_ : FlatColumn.Layout) := Int64

structure Limits where
  snapshot : Snapshot.Limits
  column : FlatColumn.Limits
  delta : DeltaPage.Limits
  maxGroupCells : Nat

def selection (field : String × FlatColumn.Layout) : FlatColumn.Selection :=
  ⟨field.1, .int64, field.2⟩

def leaf (field : String × FlatColumn.Layout) : Footer.SchemaElement :=
  ⟨some .int64, none, some field.2.repetition, field.1, none⟩

def policy : FlatColumn.Policy := ⟨5, .v2Only⟩

def decode (l : Limits) (layout : FlatColumn.Layout) : FlatColumn.DecodePage Int64 (Option DeltaPage.Error) :=
  fun _ m h body =>
    match FlatColumn.pageParameters layout m.codec h with
    | none => .error none
    | some a => (DeltaPage.decode (.signed .int64) a l.delta body).mapError some

inductive Error where
  | shape
  | bind (reason : FlatColumn.BindError)
  | cells
  | column (reason : FlatColumn.Error (Option DeltaPage.Error))
  | alignment
  deriving DecidableEq, Repr

abbrev Bindings (s : Snapshot.Checked) (schema : Schema) :=
  (i : Fin schema.width) → FlatColumn.Binding s (selection (schema.kind i))

def bindLeaves (s : Snapshot.Checked) (schema : Schema) : Except Error (Bindings s schema) := do
  if schema.width = 0 ∨ s.metadata.schema.tail.length ≠ schema.width then throw .shape
  sequenceFin fun i => do
    let b ← (FlatColumn.bindColumn s (selection (schema.kind i))).mapError .bind
    if b.columnOrdinal = i.val then pure b else throw .shape

def group {s : Snapshot.Checked} {schema : Schema} (l : Limits) (bs : Bindings s schema)
    (j : Nat) (g : Footer.RowGroup) : Except Error (Reader.RowGroup schema Cell) := do
  let n := g.numRows.toNat
  if l.maxGroupCells < n * schema.width then throw .cells
  let vs ← sequenceFin fun i =>
    (FlatColumn.readColumn (bs i) l.column policy (decode l (schema.kind i).2) j).mapError .column
  if h : ∀ i, (vs i).length = n then
    pure (AlignedColumns.toRows (⟨n, vs, h⟩ : Scan.Columns schema Cell))
  else throw .alignment

/-- Bind once, then pull complete groups through EOS or the first read error. -/
def readAll (l : Limits) (schema : Schema) (bytes : Bytes) :
    Arrow.Events.EventStream String Cell (Snapshot.Error Error) :=
  match Snapshot.check l.snapshot bytes with
  | .error e => .error e
  | .ok s =>
    match bindLeaves s schema with
    | .error e => .error (.schema e)
    | .ok bs => s.readAll (fun _ => group l bs)

/-- Independent declarations and original frames. Each frame starts a fresh
delta stream after its own raw levels. Expanded chunk size is only capped. -/
structure Chunk (l : Limits) (bytes : Bytes) (layout : FlatColumn.Layout) (g : Footer.RowGroup)
    (m : Footer.ColumnMetadata) (xs : List (Option Int64)) : Prop where
  count : m.numValues = g.numRows
  codec : m.codec = 0
  packed : 5 ∈ m.encodings
  tags : ∀ t ∈ m.encodings, t = 5 ∨ t = 3
  dictionary : m.dictionaryPageOffset = none
  index : m.indexPageOffset = none
  stored : m.totalCompressedSize ≤ (l.column.maxChunkBytes : Int)
  expanded : m.totalUncompressedSize ≤ (l.column.maxChunkBytes : Int)
  rows : g.numRows.toNat ≤ l.column.maxRows
  pages : ∃ fs parts, Page.HeaderWire.ChunkFrames l.column.framing bytes (dataSpan m) fs ∧
    List.Forall₂ (fun f slots => DeltaPage.V2Packed.FrameSlots .int64 l.delta layout bytes f slots ∧
      f.value.compressedSize ≤ l.column.maxPageBytes) fs parts ∧ xs = parts.flatten

def GroupWire (l : Limits) (bytes : Bytes) (schema : Schema)
    (g : Footer.RowGroup) (cols : Scan.Columns schema Cell) : Prop :=
  cols.rowCount = g.numRows.toNat ∧ cols.rowCount * schema.width ≤ l.maxGroupCells ∧
    ∀ i : Fin schema.width, ∃ c, g.columns[i.val]? = some c ∧
      Chunk l bytes (schema.kind i).2 g c.metadata (cols.values i)

structure File (l : Limits) where
  bytes : Bytes
  footer : Footer.Span
  metadata : Footer.Metadata
  framed : Footer.Framed l.snapshot.footer.maxFooterBytes bytes footer
  wire : Footer.Wire.FlatMetadataWire (fun _ => .int64)
    ⟨Footer.fileBytes bytes footer.start footer.stop, l.snapshot.footer.compact, l.snapshot.footer.varintMode⟩
    0 (Footer.footerLength bytes) metadata
  valid : Footer.FlatTypedValid (fun _ => .int64) footer.start l.snapshot.maxSchemaDepth metadata
  schema : Schema
  leaves : metadata.schema.tail = List.ofFn (fun i => leaf (schema.kind i))
  groups : List (Scan.Columns schema Cell)
  ordered : List.Forall₂ (GroupWire l bytes schema) metadata.rowGroups groups

def File.denote {l : Limits} (f : File l) : Scan.Observation String Cell :=
  ⟨f.schema, (f.groups.map AlignedColumns.toRows).flatten⟩

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64
