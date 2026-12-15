module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Defs
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fallback.Layout.Defs

@[expose] public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed

open WholeFile.Ordered.Codec.V2Plain.Layout (GroupTotals DisjointChunks FrameTotals Separate)

namespace Layout

/-- A positive local PLAIN span contains at least one PLAIN header even
with zero rows. Nonempty optional level sections use RLE. This checks
inclusion of used tags, independently of either scanner's policy. -/
def Covers (layout : FlatPage.Layout) (rows : Nat) (chunk : Chunk) (codes : List Int) : Prop :=
  match chunk with
  | .plain _ _ => 0 ∈ codes ∧ (layout = .optional → 0 < rows → 3 ∈ codes)
  | .dictionary _ _ bs => Fallback.Layout.Covers layout rows bs codes

/-- Original headers and encoded bodies. Indexed pages count the width
and runs once, irrespective of the number of words they select. -/
def extent : Chunk → Nat
  | .plain _ bs => (bs.map fun b => b.frame.header.stop - b.frame.header.start + b.size).sum
  | .dictionary _ d bs => Fallback.Layout.extent d bs

def Declared (layout : FlatPage.Layout) (rows : Nat) (chunk : Chunk) (m : Footer.ColumnMetadata) : Prop :=
  Covers layout rows chunk m.encodings ∧ m.totalUncompressedSize = m.totalCompressedSize

/-- Framing budgets follow the original offset at each footer position. -/
def framing (l : Limits) (m : Footer.ColumnMetadata) : Page.Limits :=
  if m.dictionaryPageOffset.isSome then l.dictionary.page else l.plain.groups.page

end Layout

variable {l : Limits} (file : File l)

/-- Independent restrictions on all original columns, before projection.
Separation is a local-file condition with no physical ordering rule. -/
structure File.LocalLayout : Prop where
  columns : ∀ g ∈ file.metadata.rowGroups, ∀ (i : Fin file.fields.length) c,
    g.columns[i.val]? = some c → ∀ chunk : Chunk,
      chunk.Wire l file.bytes file.footer.start file.fields[i.val] g.numRows.toNat c.metadata →
      Layout.Declared file.fields[i.val].layout g.numRows.toNat chunk c.metadata
  groups : ∀ g ∈ file.metadata.rowGroups, GroupTotals g
  separate : DisjointChunks file.footer.start file.metadata.rowGroups

/-- Compare with the frames read using each original column's own scanner
budget. Separation covers entire page extents, including headers. -/
def File.LayoutRead : Prop :=
  ∃ groups : List (List WholeFile.Ordered.Codec.V2Plain.Layout.Chunk),
    List.Forall₂ (fun g ps => FrameTotals g ps ∧ List.Forall₂ (fun c p =>
      Page.columnSpan file.footer.start c.metadata = some p.span ∧
      Page.readChunk (Layout.framing l c.metadata) file.bytes p.span = .ok p.frames ∧
      V2.Layout.Accounted c.metadata p.frames) g.columns ps) file.metadata.rowGroups groups ∧
    groups.flatten.Pairwise (fun a b => Separate a.span b.span ∧
      ∀ f ∈ a.frames, ∀ h ∈ b.frames, f.payload.stop ≤ h.header.start ∨ h.payload.stop ≤ f.header.start)

end Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed
