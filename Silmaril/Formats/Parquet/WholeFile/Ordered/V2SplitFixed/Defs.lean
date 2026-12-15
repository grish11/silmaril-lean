module

public import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Fixed.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.Reader.Defs

/-! Opt-in BYTE_STREAM_SPLIT on original FIXED_LEN_BYTE_ARRAY leaves.
The requested schema describes every original leaf. No projection or IPC. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed

open Silmaril.Relational
open ByteStreamSplitPage.V2Fixed (FrameSlots)

/-- A width belongs to a single original schema position. -/
structure Kind where
  layout : FlatColumn.Layout
  width : Nat
  deriving DecidableEq, Repr

abbrev Schema := Scan.Schema String Kind
abbrev Cell (_ : Kind) := Bytes

def selection (field : String × Kind) : FlatColumn.Selection :=
  ⟨field.1, .fixedLenByteArray, field.2.layout⟩

def leaf (field : String × Kind) : Footer.SchemaElement :=
  ⟨some .fixedLenByteArray, some field.2.width, some field.2.layout.repetition, field.1, none⟩

structure Limits where
  snapshot : Snapshot.Limits
  column : FlatColumn.Limits
  maxGroupCells : Nat

/-- The flat column reader checks version and encoding before the callback. -/
def policy : FlatColumn.Policy := ⟨9, .v2Only⟩

/-- The page byte cap also bounds a single cell width, even on all-null pages. -/
def pageLimits (col : FlatColumn.Limits) : ByteStreamSplitPage.Limits :=
  ⟨⟨col.maxPageBytes, col.maxPageBytes, ⟨col.maxRows, col.maxPageBytes⟩, 0⟩,
    ⟨col.maxRows, col.maxPageBytes, col.maxPageBytes⟩⟩

inductive DecodeError where
  | nonDataPage
  | split (reason : ByteStreamSplitPage.Error)
  | unexpectedKind
  deriving DecidableEq, Repr

/-- Use the bound layout for definitions and the original column physical
type for scalar selection. Keep each cell opaque. -/
def decodePage (col : FlatColumn.Limits) (layout : FlatColumn.Layout) :
    FlatColumn.DecodePage Bytes DecodeError := fun e m h body => do
  let some a := FlatColumn.pageParameters layout m.codec h | throw .nonDataPage
  let ⟨.fixedLenBytes _, xs⟩ ← (ByteStreamSplitPage.decode e m.physicalType a (pageLimits col) body).mapError .split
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
    if b.columnOrdinal = i.val ∧ b.leaf.typeLength = some ((schema.kind i).2.width : Int)
      then pure b else throw .shape

def group {s : Snapshot.Checked} {schema : Schema} (l : Limits) (bs : Bindings s schema)
    (j : Nat) (g : Footer.RowGroup) : Except Error (Reader.RowGroup schema Cell) := do
  let n := g.numRows.toNat
  if l.maxGroupCells < n * schema.width then throw .cells
  let vs ← sequenceFin fun i =>
    (FlatColumn.readColumn (bs i) l.column policy (decodePage l.column (schema.kind i).2.layout) j).mapError .column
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

/-- Local caps and original pages at one leaf. The RLE declaration for used
definition bytes is independent evidence, beyond the flat reader's tag gate. -/
structure Chunk (col : FlatColumn.Limits) (s : Bytes) (k : Kind)
    (g : Footer.RowGroup) (m : Footer.ColumnMetadata) (xs : List (Option Bytes)) : Prop
    extends Footer.Wire.Fixed.Split g m where
  stored : m.totalCompressedSize ≤ (col.maxChunkBytes : Int)
  expanded : m.totalUncompressedSize ≤ (col.maxChunkBytes : Int)
  rows : g.numRows.toNat ≤ col.maxRows
  length : xs.length = g.numRows.toNat
  pages : ∃ fs parts,
    Page.HeaderWire.ChunkFrames col.framing s (Int32ByteArrayGroup.V2Plain.dataSpan m) fs ∧
    List.Forall₂ (FrameSlots k.width (pageLimits col) k.layout s) fs parts ∧
    (∀ f ∈ fs, ∀ h, f.value.kind = .dataV2 h → 0 < h.definitionBytes → 3 ∈ m.encodings) ∧
    xs = parts.flatten

/-- The footer and column evidence share the same source bytes. Every
original leaf has an independent tag-9 witness at its own ordinal. -/
def GroupWire (l : Limits) (bytes : Bytes) (schema : Schema)
    (g : Footer.RowGroup) (cols : Scan.Columns schema Cell) : Prop :=
  cols.rowCount = g.numRows.toNat ∧ cols.rowCount * schema.width ≤ l.maxGroupCells ∧
    ∀ i : Fin schema.width, ∃ c, g.columns[i.val]? = some c ∧
      Chunk l.column bytes (schema.kind i).2 g c.metadata (cols.values i)

/-- Only the independent root grammar differs. Both use the same reader. -/
abbrev Root := Footer.Wire.Fixed.Root

structure File (l : Limits) (root : Root := .strict) extends Footer.Wire.Fixed.Source l.snapshot root where
  schema : Schema
  leaves : metadata.schema.tail = List.ofFn (fun i => leaf (schema.kind i))
  groups : List (Scan.Columns schema Cell)
  ordered : List.Forall₂ (GroupWire l bytes schema) metadata.rowGroups groups

def File.denote {l : Limits} {r : Root} (f : File l r) : Scan.Observation String Cell :=
  ⟨f.schema, (f.groups.map AlignedColumns.toRows).flatten⟩

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed
