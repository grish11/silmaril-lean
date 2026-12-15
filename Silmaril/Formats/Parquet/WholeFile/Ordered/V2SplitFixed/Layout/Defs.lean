module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Float.Layout.Defs

/-! Additional layout checks for independently witnessed flat BYTE_STREAM_SPLIT fixed-length byte arrays. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed

open Codec.V2Plain.Layout (GroupTotals FrameTotals Framed Separate)
open Snapshot.FlatInt32Dictionary.V2.Layout (Accounted)

namespace Layout

export V2Float.Layout (Covers Declared headers definitions)

/-- The shared footer arithmetic needs repetition and position. No scalar
width or value is inferred from this projection. -/
def layouts (schema : Schema) : V2Float.Schema :=
  ⟨schema.width, fun i => ((schema.kind i).1, (schema.kind i).2.layout)⟩

def footerOK (schema : Schema) (start : Nat) (gs : List Footer.RowGroup) : Bool :=
  V2Float.Layout.footerOK (layouts schema) start gs

/-- Run just the additional footer checks on the original snapshot.
Their equivalence to page accounting requires independent V2SplitFixed.File evidence. -/
def check (l : Limits) (schema : Schema) (bytes : Bytes) : Bool :=
  match Snapshot.check (Failure := Error) l.snapshot bytes with
  | .error _ => false
  | .ok s =>
    match bindLeaves s schema with
    | .error _ => false
    | .ok _ => footerOK schema s.footer.start s.metadata.rowGroups

/-- Compact headers plus raw definitions and one byte per lane per present cell. -/
def Extent (k : Kind) (fs : List Page.Frame) (xs : List (Option Bytes)) : Prop :=
  (fs.map (FlatColumn.pageSlots ∘ Page.Frame.value)).sum = xs.length ∧
  RecursiveSchema.Repeated.Chunk.storedChunkBytes fs =
    headers fs + definitions fs + k.width * (xs.filterMap id).length ∧
  (0 < definitions fs ↔ k.layout = .optional ∧ 0 < xs.length) ∧
  (k.layout = .required → (xs.filterMap id).length = xs.length)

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
    c.metadata.totalUncompressedSize = c.metadata.totalCompressedSize) ∧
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

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed
