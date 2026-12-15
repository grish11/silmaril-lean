module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fallback.Defs
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.Defs

@[expose] public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fallback

open DictionaryChunk (Dictionary)
open DictionaryChunk.V2.Fallback (ColumnWire Data)
open WholeFile.Ordered.Codec.V2Plain.Layout (Chunk GroupTotals DisjointChunks FrameTotals Separate)

namespace Layout

/-- The leading dictionary uses PLAIN even if every data page is indexed.
Tag 8 is needed only when an indexed data page occurs. Extra tags are unchecked. -/
def Covers (layout : FlatPage.Layout) (rows : Nat) (bs : List Data) (codes : List Int) : Prop :=
  0 ∈ codes ∧ (∀ b, Data.indexed b ∈ bs → 8 ∈ codes) ∧ (layout = .optional → 0 < rows → 3 ∈ codes)

/-- Raw definitions followed by the width and ID runs or by PLAIN words. -/
def bodySize : Data → Nat
  | .indexed b => b.size
  | .plain b => b.size

/-- Count each original header once, including the leading dictionary header. -/
def extent (d : Dictionary) (bs : List Data) : Nat :=
  d.frame.header.stop - d.frame.header.start + 4 * d.entries.size +
    (bs.map fun b => b.frame.header.stop - b.frame.header.start + bodySize b).sum

def Declared (layout : FlatPage.Layout) (rows : Nat) (bs : List Data) (m : Footer.ColumnMetadata) : Prop :=
  Covers layout rows bs m.encodings ∧ m.totalUncompressedSize = m.totalCompressedSize

end Layout

variable {l : Limits} (file : File l)

/-- Independent checks over all footer positions. Pairwise separation
is an additional local-file restriction, with no physical ordering rule. -/
structure File.LocalLayout : Prop where
  columns : ∀ g ∈ file.metadata.rowGroups, ∀ (i : Fin file.fields.length) c,
    g.columns[i.val]? = some c → ∀ span d bs,
      ColumnWire l.dictionary file.bytes file.footer.start file.fields[i.val] g.numRows.toNat c.metadata span d bs →
      Layout.Declared file.fields[i.val].layout g.numRows.toNat bs c.metadata
  groups : ∀ g ∈ file.metadata.rowGroups, GroupTotals g
  separate : DisjointChunks file.footer.start file.metadata.rowGroups

/-- Exact declarations for the actual frames in footer and column order.
Every page in one chunk is separate from every page in another. -/
def File.LayoutRead : Prop :=
  ∃ groups : List (List Chunk),
    List.Forall₂ (fun g ps => FrameTotals g ps ∧ List.Forall₂ (fun c p =>
      Page.columnSpan file.footer.start c.metadata = some p.span ∧
      Page.readChunk l.dictionary.page file.bytes p.span = .ok p.frames ∧
      V2.Layout.Accounted c.metadata p.frames) g.columns ps) file.metadata.rowGroups groups ∧
    groups.flatten.Pairwise (fun a b => Separate a.span b.span ∧
      ∀ f ∈ a.frames, ∀ h ∈ b.frames, f.payload.stop ≤ h.header.start ∨ h.payload.stop ≤ f.header.start)

end Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fallback
