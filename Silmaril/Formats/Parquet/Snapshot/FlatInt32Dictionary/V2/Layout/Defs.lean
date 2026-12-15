module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Layout.Defs

/-! Independent declaration and byte accounting for the codec-0 dictionary profile. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2

open DictionaryChunk (Dictionary)
open DictionaryChunk.V2 (Block)
open RecursiveSchema.Repeated.Chunk (storedChunkBytes rawChunkBytes)
open WholeFile.Ordered.Codec.V2Plain.Layout (Chunk GroupTotals DisjointChunks FrameTotals Separate)

namespace Layout

/-- Check inclusion of each original page tag and RLE for any nonempty
raw level section. The hybrid dictionary ID stream is identified by tag 8. -/
def Advertises (codes : List Int) (f : Page.Frame) : Prop :=
  match f.value.kind with
  | .dictionary d => d.encoding ∈ codes
  | .dataV2 i => i.encoding ∈ codes ∧ (0 < i.repetitionBytes + i.definitionBytes → 3 ∈ codes)
  | _ => False

/-- Footer-only test for the used encodings. No ordering, uniqueness
or exclusion of additional declared tags is imposed. -/
def Covers (layout : FlatPage.Layout) (rows : Nat) (codes : List Int) : Prop :=
  0 ∈ codes ∧ 8 ∈ codes ∧ (layout = .optional → 0 < rows → 3 ∈ codes)

/-- The leading page contributes its header and PLAIN words. Each data
page contributes its header, definition bytes, one width byte and all runs.
The expanded total counts encoded IDs, not the INT32 values they select. -/
def extent (d : Dictionary) (bs : List Block) : Nat :=
  d.frame.header.stop - d.frame.header.start + 4 * d.entries.size +
    (bs.map fun b => b.frame.header.stop - b.frame.header.start +
      b.definitions.length + 1 + b.runs.length).sum

/-- For codec 0 the two declared totals must agree. -/
def Declared (layout : FlatPage.Layout) (rows : Nat) (m : Footer.ColumnMetadata) : Prop :=
  Covers layout rows m.encodings ∧ m.totalUncompressedSize = m.totalCompressedSize

/-- Compare the declarations against the original frame sequence. -/
def Accounted (m : Footer.ColumnMetadata) (fs : List Page.Frame) : Prop :=
  (∀ f ∈ fs, Advertises m.encodings f) ∧
    m.totalCompressedSize = (storedChunkBytes fs : Int) ∧
    m.totalUncompressedSize = (rawChunkBytes fs : Int)

end Layout

variable {l : Limits} (file : File l)

/-- Independent checks over all footer positions. Pairwise separation
is an additional local-file restriction, with no physical ordering rule. -/
structure File.LocalLayout : Prop where
  columns : ∀ g ∈ file.metadata.rowGroups, ∀ (i : Fin file.fields.length) c,
    g.columns[i.val]? = some c → Layout.Declared file.fields[i.val].layout g.numRows.toNat c.metadata
  groups : ∀ g ∈ file.metadata.rowGroups, GroupTotals g
  separate : DisjointChunks file.footer.start file.metadata.rowGroups

/-- Exact declarations for the actual frames in footer and column order.
Every page in one chunk is separate from every page in another. -/
def File.LayoutRead : Prop :=
  ∃ groups : List (List Chunk),
    List.Forall₂ (fun g ps => FrameTotals g ps ∧ List.Forall₂ (fun c p =>
      Page.columnSpan file.footer.start c.metadata = some p.span ∧
      Page.readChunk l.dictionary.page file.bytes p.span = .ok p.frames ∧
      Layout.Accounted c.metadata p.frames) g.columns ps) file.metadata.rowGroups groups ∧
    groups.flatten.Pairwise (fun a b => Separate a.span b.span ∧
      ∀ f ∈ a.frames, ∀ h ∈ b.frames, f.payload.stop ≤ h.header.start ∨ h.payload.stop ≤ f.header.start)

end Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2
