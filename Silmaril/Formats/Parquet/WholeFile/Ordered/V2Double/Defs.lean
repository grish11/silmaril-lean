module

public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Double.Defs
public import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Compatible.Defs
public import Silmaril.Formats.Parquet.Footer.Validation.FlatInt32.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.Reader.Defs

/-! An opt-in instantiation of the checked snapshot and flat column readers.
The requested schema describes every original leaf. No projection or IPC. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Double

open Silmaril.Relational
open ByteStreamSplitPage.V2Double (FrameSlots)

abbrev Schema := Scan.Schema String FlatColumn.Layout
abbrev Cell (_ : FlatColumn.Layout) := UInt64

structure Limits where
  snapshot : Snapshot.Limits
  column : FlatColumn.Limits
  maxGroupCells : Nat

def selection (field : String × FlatColumn.Layout) : FlatColumn.Selection :=
  ⟨field.1, .double, field.2⟩

def leaf (field : String × FlatColumn.Layout) : Footer.SchemaElement :=
  ⟨some .double, none, some field.2.repetition, field.1, none⟩

/-- The flat column reader checks version and encoding before the callback. -/
def policy : FlatColumn.Policy := ⟨9, .v2Only⟩

def pageLimits (col : FlatColumn.Limits) : ByteStreamSplitPage.Limits :=
  ⟨⟨col.maxPageBytes, col.maxPageBytes, ⟨col.maxRows, col.maxPageBytes⟩, 0⟩,
   ⟨col.maxRows, col.maxPageBytes, 8⟩⟩

inductive DecodeError where
  | nonDataPage
  | split (reason : ByteStreamSplitPage.Error)
  | unexpectedKind
  deriving DecidableEq, Repr

/-- Use the bound layout for definitions and the original column physical
type for scalar selection. Keep the binary64 word without numeric conversion. -/
def decodePage (col : FlatColumn.Limits) (layout : FlatColumn.Layout) :
    FlatColumn.DecodePage UInt64 DecodeError := fun e m h body => do
  let some a := FlatColumn.pageParameters layout m.codec h | throw .nonDataPage
  let ⟨.doubleBits, xs⟩ ← (ByteStreamSplitPage.decode e m.physicalType a (pageLimits col) body).mapError .split
    | throw .unexpectedKind
  pure xs

inductive Error where
  | shape
  | bind (reason : FlatColumn.BindError)
  | cells
  | column (reason : FlatColumn.Error DecodeError)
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
    (FlatColumn.readColumn (bs i) l.column policy (decodePage l.column (schema.kind i).2) j).mapError .column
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

/-- Local eligibility at an original DOUBLE ordinal. The two chunk totals
are capped separately. No aggregate layout or disjointness is asserted. -/
structure Chunk (col : FlatColumn.Limits) (s : Bytes) (layout : FlatColumn.Layout)
    (g : Footer.RowGroup) (m : Footer.ColumnMetadata) (xs : List (Option UInt64)) : Prop where
  count : m.numValues = g.numRows
  codec : m.codec = 0
  declared : 9 ∈ m.encodings
  tags : ∀ t ∈ m.encodings, t = 9 ∨ t = 3
  dictionary : m.dictionaryPageOffset = none
  index : m.indexPageOffset = none
  stored : m.totalCompressedSize ≤ (col.maxChunkBytes : Int)
  expanded : m.totalUncompressedSize ≤ (col.maxChunkBytes : Int)
  rows : g.numRows.toNat ≤ col.maxRows
  length : xs.length = g.numRows.toNat
  pages : ∃ fs parts,
    Page.HeaderWire.ChunkFrames col.framing s (Int32ByteArrayGroup.V2Plain.dataSpan m) fs ∧
    List.Forall₂ (FrameSlots (pageLimits col) layout s) fs parts ∧ xs = parts.flatten

/-- The footer and column evidence share the same source bytes. Every
original leaf has an independent tag-9 witness at its own ordinal. -/
def GroupWire (l : Limits) (bytes : Bytes) (schema : Schema)
    (g : Footer.RowGroup) (cols : Scan.Columns schema Cell) : Prop :=
  cols.rowCount = g.numRows.toNat ∧ cols.rowCount * schema.width ≤ l.maxGroupCells ∧
    ∀ i : Fin schema.width, ∃ c, g.columns[i.val]? = some c ∧
      Chunk l.column bytes (schema.kind i).2 g c.metadata (cols.values i)

/-- Only the independent root grammar differs. Both use the same reader. -/
inductive Root where
  | strict
  | compatible

def Root.wire : Root → ThriftCompact.Traversal.Reader → Nat → Nat → Footer.Metadata → Prop
  | .strict => Footer.Wire.FlatMetadataWire (fun _ => .double)
  | .compatible => Footer.Wire.Compatible.MetadataWire (fun _ => .double)

structure File (l : Limits) (root : Root := .strict) where
  bytes : Bytes
  footer : Footer.Span
  metadata : Footer.Metadata
  framed : Footer.Framed l.snapshot.footer.maxFooterBytes bytes footer
  wire : root.wire
    ⟨Footer.fileBytes bytes footer.start footer.stop, l.snapshot.footer.compact, l.snapshot.footer.varintMode⟩
    0 (Footer.footerLength bytes) metadata
  valid : Footer.FlatTypedValid (fun _ => .double) footer.start l.snapshot.maxSchemaDepth metadata
  schema : Schema
  leaves : metadata.schema.tail = List.ofFn (fun i => leaf (schema.kind i))
  groups : List (Scan.Columns schema Cell)
  ordered : List.Forall₂ (GroupWire l bytes schema) metadata.rowGroups groups

def File.denote {l : Limits} {r : Root} (f : File l r) : Scan.Observation String Cell :=
  ⟨f.schema, (f.groups.map AlignedColumns.toRows).flatten⟩

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Double
