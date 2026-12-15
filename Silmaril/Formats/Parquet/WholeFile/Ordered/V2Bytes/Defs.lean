module

public import Silmaril.Formats.Parquet.DeltaPage.V2Bytes.Defs
public import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Compatible.Defs
public import Silmaril.Formats.Parquet.Footer.Validation.FlatInt32.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.Reader.Defs

/-! An opt-in instantiation of the checked snapshot and flat column readers.
The requested schema describes every original leaf. No projection or IPC. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes

open Silmaril.Relational
open DeltaPage.V2Bytes (policy decodePage)

abbrev Schema := Scan.Schema String FlatColumn.Layout
abbrev Cell (_ : FlatColumn.Layout) := Bytes

structure Limits where
  snapshot : Snapshot.Limits
  column : FlatColumn.Limits
  delta : DeltaPage.Limits
  maxGroupCells : Nat

def selection (field : String × FlatColumn.Layout) : FlatColumn.Selection :=
  ⟨field.1, .byteArray, field.2⟩

def leaf (field : String × FlatColumn.Layout) : Footer.SchemaElement :=
  ⟨some .byteArray, none, some field.2.repetition, field.1, none⟩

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
    (FlatColumn.readColumn (bs i) l.column policy (decodePage l.delta (schema.kind i).2) j).mapError .column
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

/-- The footer and column evidence share the same source bytes. Every
original leaf has an independent tag-7 witness at its own ordinal. -/
def GroupWire (l : Limits) (bytes : Bytes) (schema : Schema)
    (g : Footer.RowGroup) (cols : Scan.Columns schema Cell) : Prop :=
  cols.rowCount = g.numRows.toNat ∧ cols.rowCount * schema.width ≤ l.maxGroupCells ∧
    ∀ i : Fin schema.width, ∃ c, g.columns[i.val]? = some c ∧
      DeltaPage.V2Bytes.Chunk l.column l.delta bytes (schema.kind i).2 g c.metadata (cols.values i)

/-- Only the independent root grammar differs. Both use the same reader. -/
inductive Root where
  | strict
  | compatible

def Root.wire : Root → ThriftCompact.Traversal.Reader → Nat → Nat → Footer.Metadata → Prop
  | .strict => Footer.Wire.FlatMetadataWire (fun _ => .byteArray)
  | .compatible => Footer.Wire.Compatible.MetadataWire (fun _ => .byteArray)

structure File (l : Limits) (root : Root := .strict) where
  bytes : Bytes
  footer : Footer.Span
  metadata : Footer.Metadata
  framed : Footer.Framed l.snapshot.footer.maxFooterBytes bytes footer
  wire : root.wire
    ⟨Footer.fileBytes bytes footer.start footer.stop, l.snapshot.footer.compact, l.snapshot.footer.varintMode⟩
    0 (Footer.footerLength bytes) metadata
  valid : Footer.FlatTypedValid (fun _ => .byteArray) footer.start l.snapshot.maxSchemaDepth metadata
  schema : Schema
  leaves : metadata.schema.tail = List.ofFn (fun i => leaf (schema.kind i))
  groups : List (Scan.Columns schema Cell)
  ordered : List.Forall₂ (GroupWire l bytes schema) metadata.rowGroups groups

def File.denote {l : Limits} {r : Root} (f : File l r) : Scan.Observation String Cell :=
  ⟨f.schema, (f.groups.map AlignedColumns.toRows).flatten⟩

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes
