module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Float.Layout.Defs

/-! Additional layout checks for independently witnessed flat BYTE_STREAM_SPLIT INT64 files. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64

open Codec.V2Plain.Layout (GroupTotals FrameTotals Framed Separate)
open Snapshot.FlatInt32Dictionary.V2.Layout (Accounted)

namespace Layout

-- Tag usage, group arithmetic and half-open intervals are independent of
-- scalar width. Reuse exactly the same checks as the tag-9 FLOAT profile.
export V2Float.Layout (Covers Declared groupOK footerOK headers definitions)

/-- Run just the additional footer checks on the original snapshot.
Their equivalence to page accounting requires independent V2SplitInt64.File evidence. -/
def check (l : Limits) (schema : Schema) (bytes : Bytes) : Bool :=
  match Snapshot.check (Failure := Error) l.snapshot bytes with
  | .error _ => false
  | .ok s =>
    match bindLeaves s schema with
    | .error _ => false
    | .ok _ => footerOK schema s.footer.start s.metadata.rowGroups

/-- Each present word contributes one byte to each of eight page-local lanes. -/
def Extent (layout : FlatColumn.Layout) (fs : List Page.Frame) (xs : List (Option Int64)) : Prop :=
  (fs.map (FlatColumn.pageSlots ∘ Page.Frame.value)).sum = xs.length ∧
  RecursiveSchema.Repeated.Chunk.storedChunkBytes fs =
    headers fs + definitions fs + 8 * (xs.filterMap id).length ∧
  (0 < definitions fs ↔ layout = .optional ∧ 0 < xs.length) ∧
  (layout = .required → (xs.filterMap id).length = xs.length)

/-- A positive data-section interval with its complete independent Compact chain and slot count. -/
def Original (l : Limits) (bytes : Bytes) (start : Nat) (c : Footer.ColumnChunk)
    (p : Codec.V2Plain.Layout.Chunk) : Prop :=
  Framed l.column.framing bytes start c p ∧
    4 ≤ p.span.start ∧ p.span.start < p.span.stop ∧ p.span.stop ≤ start ∧ p.frames ≠ [] ∧
    (p.frames.map (FlatColumn.pageSlots ∘ Page.Frame.value)).sum = c.metadata.numValues.toNat

end Layout

/-- Additional arithmetic and geometry conditions on the original metadata.
The data spans use the data offsets and stored lengths directly. No ordering
or adjacency of distinct positions is required. -/
def File.Geometry {l : Limits} {r : Root} (file : File l r) : Prop :=
  (∀ g ∈ file.metadata.rowGroups, ∀ (i : Fin file.schema.width) c, g.columns[i.val]? = some c →
    Layout.Declared (file.schema.kind i).2 g.numRows.toNat c.metadata) ∧
  (∀ g ∈ file.metadata.rowGroups, GroupTotals g) ∧
  ((file.metadata.rowGroups.flatMap (·.columns)).map
    (fun c => Int32ByteArrayGroup.V2Plain.dataSpan c.metadata)).Pairwise Separate

/-- Account for complete original frames, in group and leaf order. Separation
is an extra local-file restriction on distinct chunks, including their headers. -/
def File.LocalLayout {l : Limits} {r : Root} (file : File l r) : Prop :=
  ∃ ps : List (List Codec.V2Plain.Layout.Chunk),
    List.Forall₂ (fun g xs => FrameTotals g xs ∧ List.Forall₂ (fun c p =>
      Layout.Original l file.bytes file.footer.start c p ∧ Accounted c.metadata p.frames) g.columns xs)
      file.metadata.rowGroups ps ∧
    ps.flatten.Pairwise (fun a b => Separate a.span b.span ∧
      ∀ f ∈ a.frames, ∀ h ∈ b.frames, f.payload.stop ≤ h.header.start ∨ h.payload.stop ≤ f.header.start)

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64
