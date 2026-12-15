module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Defs
public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Snappy.Defs

/-! Opt-in codec-1 V2 BYTE_STREAM_SPLIT on all original physical INT64 leaves. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy

open Silmaril.Relational
open ByteStreamSplitPage.V2Int64.Snappy (FrameSlots)

structure PageCaps where
  stored : Nat
  expanded : Nat

structure Limits extends V2SplitInt64.Limits where
  page : PageCaps
  maxFileBytes : Nat
  maxGroups : Nat
  maxRows : Nat
  maxCells : Nat

/-- The common flat column page cap still applies. Before the shared decoder,
bound each body size separately, including the raw definition prefix. -/
def boundedPage (caps : PageCaps) (col : FlatColumn.Limits) (layout : FlatColumn.Layout) :
    FlatColumn.DecodePage Int64 DecodeError := fun e m h body =>
  if caps.stored < h.compressedSize then .error (.split (.page (.payload .compressedLimit)))
  else if caps.expanded < h.uncompressedSize then .error (.split (.page (.payload .outputLimit)))
  else decodePage col layout e m h body

inductive Error where
  | binding (reason : V2Int64.Error)
  | budget
  | cells
  | column (reason : FlatColumn.Error DecodeError)
  | alignment
  deriving DecidableEq, Repr

def group {s : Snapshot.Checked} {schema : Schema} (l : Limits) (bs : Bindings s schema)
    (j : Nat) (g : Footer.RowGroup) : Except Error (Reader.RowGroup schema Cell) := do
  let n := g.numRows.toNat
  if l.maxGroupCells < n * schema.width then throw .cells
  let vs ← sequenceFin fun i =>
    (FlatColumn.readColumnFor .snappy (bs i) l.column policy (boundedPage l.page l.column (schema.kind i).2) j).mapError .column
  if h : ∀ i, (vs i).length = n then
    pure (AlignedColumns.toRows (⟨n, vs, h⟩ : Scan.Columns schema Cell))
  else throw .alignment

/-- Use the checked footer total. Binding requires the whole positional schema. -/
abbrev Fits (l : Limits) (schema : Schema) (m : Footer.Metadata) : Prop :=
  m.rowGroups.length ≤ l.maxGroups ∧ m.numRows.toNat ≤ l.maxRows ∧
    m.numRows.toNat * schema.width ≤ l.maxCells

/-- Bound the input before opening and footer counts before traversal.
A failed group contributes only its terminal error, never a partial batch. -/
def readAll (l : Limits) (schema : Schema) (bytes : Bytes) :
    Arrow.Events.EventStream String Cell (Snapshot.Error Error) :=
  if l.maxFileBytes < bytes.length then .error (.input .budget)
  else match Snapshot.check l.snapshot bytes with
  | .error e => .error e
  | .ok s =>
    if Fits l schema s.metadata then
      match bindLeaves s schema with
      | .error e => .error (.schema (.binding e))
      | .ok bs => s.readAll (fun _ => group l bs)
    else .error (.input .budget)

/-- Local eligibility at an original INT64 ordinal. The two chunk totals
are capped separately. No aggregate layout or disjointness is asserted. -/
structure Chunk (caps : PageCaps) (col : FlatColumn.Limits) (s : Bytes) (layout : FlatColumn.Layout)
    (g : Footer.RowGroup) (m : Footer.ColumnMetadata) (xs : List (Option Int64)) : Prop where
  count : m.numValues = g.numRows
  codec : m.codec = 1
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
    List.Forall₂ (FrameSlots (pageLimits col) layout s) fs parts ∧
    (∀ f ∈ fs, f.value.compressedSize ≤ caps.stored ∧ f.value.uncompressedSize ≤ caps.expanded) ∧
    xs = parts.flatten

/-- The footer and column evidence share the same source bytes. Every
original leaf has an independent tag-9 witness at its own ordinal. -/
def GroupWire (l : Limits) (bytes : Bytes) (schema : Schema)
    (g : Footer.RowGroup) (cols : Scan.Columns schema Cell) : Prop :=
  cols.rowCount = g.numRows.toNat ∧ cols.rowCount * schema.width ≤ l.maxGroupCells ∧
    ∀ i : Fin schema.width, ∃ c, g.columns[i.val]? = some c ∧
      Chunk l.page l.column bytes (schema.kind i).2 g c.metadata (cols.values i)

structure File (l : Limits) (root : Root := .strict) where
  bytes : Bytes
  footer : Footer.Span
  metadata : Footer.Metadata
  framed : Footer.Framed l.snapshot.footer.maxFooterBytes bytes footer
  wire : root.wire
    ⟨Footer.fileBytes bytes footer.start footer.stop, l.snapshot.footer.compact, l.snapshot.footer.varintMode⟩
    0 (Footer.footerLength bytes) metadata
  valid : Footer.FlatTypedValid (fun _ => .int64) footer.start l.snapshot.maxSchemaDepth metadata
  schema : Schema
  leaves : metadata.schema.tail = List.ofFn (fun i => leaf (schema.kind i))
  groups : List (Scan.Columns schema Cell)
  ordered : List.Forall₂ (GroupWire l bytes schema) metadata.rowGroups groups

def File.denote {l : Limits} {r : Root} (f : File l r) : Scan.Observation String Cell :=
  ⟨f.schema, (f.groups.map AlignedColumns.toRows).flatten⟩

/-- Aggregate read gates, separate from the original footer and page evidence. -/
def File.admitted {l : Limits} {r : Root} (f : File l r) : Prop :=
  f.bytes.length ≤ l.maxFileBytes ∧ Fits l f.schema f.metadata

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy
