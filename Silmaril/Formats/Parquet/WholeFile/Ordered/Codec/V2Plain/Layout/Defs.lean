module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Sizes.Defs

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain

open RecursiveSchema.Repeated.Chunk (rawChunkBytes storedChunkBytes)

namespace Layout

/-- RowGroup field 2 is required. Field 6 constrains the stored total
only when present. Both sums include each column's original page headers. -/
def GroupTotals (g : Footer.RowGroup) : Prop :=
  g.totalByteSize = (g.columns.map (·.metadata.totalUncompressedSize)).sum ∧
    (g.totalCompressedSize = none ∨ g.totalCompressedSize = some (g.columns.map (·.metadata.totalCompressedSize)).sum)

/-- Nonempty half-open spans may touch and may occur in either order. -/
def Separate (a b : Footer.Span) : Prop := a.stop ≤ b.start ∨ b.stop ≤ a.start

/-- Enumerate page-data intervals in footer order. A missing span fails
the entire enumeration. Equal spans at distinct positions remain distinct entries. -/
def spans (footerStart : Nat) (groups : List Footer.RowGroup) : Option (List Footer.Span) :=
  (groups.flatMap (·.columns)).mapM fun c => Page.columnSpan footerStart c.metadata

/-- Additional local in-file profile restriction, both within and across
groups. It imposes no order, adjacency or row-group bounding interval. -/
def DisjointChunks (footerStart : Nat) (groups : List Footer.RowGroup) : Prop :=
  ∃ ss, spans footerStart groups = some ss ∧ ss.Pairwise Separate

structure Chunk where
  span : Footer.Span
  frames : List Page.Frame

def Framed (limits : Page.Limits) (source : Bytes) (footerStart : Nat)
    (c : Footer.ColumnChunk) (part : Chunk) : Prop :=
  Page.columnSpan footerStart c.metadata = some part.span ∧
    Page.HeaderWire.ChunkFrames limits source part.span part.frames

/-- Expanded and stored sums over original page frames in one group. -/
def FrameTotals (g : Footer.RowGroup) (parts : List Chunk) : Prop :=
  g.totalByteSize = (↑(parts.map (fun p => rawChunkBytes p.frames)).sum : Int) ∧
    (g.totalCompressedSize = none ∨
      g.totalCompressedSize = some (↑(parts.map (fun p => storedChunkBytes p.frames)).sum : Int))

end Layout

variable {limits : Int32ByteArrayGroup.Limits}

/-- Independent restrictions on every original chunk before any selection. -/
structure File.LocalLayout (file : File limits) : Prop where
  chunks : file.ExactSizes
  groups : ∀ g ∈ file.metadata.rowGroups, Layout.GroupTotals g
  separate : Layout.DisjointChunks file.footer.start file.metadata.rowGroups

/-- Actual frames in footer and leaf order, exact row-group sizes and
separation of all original page extents across distinct chunks. -/
def File.LayoutRead (file : File limits) : Prop :=
  ∃ groups : List (List Layout.Chunk),
    List.Forall₂ (fun g ps => Layout.FrameTotals g ps ∧
      List.Forall₂ (fun c p => Layout.Framed limits.column.framing file.bytes file.footer.start c p ∧
        Page.readChunk limits.column.framing file.bytes p.span = .ok p.frames) g.columns ps)
      file.metadata.rowGroups groups ∧
    groups.flatten.Pairwise (fun a b => Layout.Separate a.span b.span ∧
      ∀ f ∈ a.frames, ∀ h ∈ b.frames, f.payload.stop ≤ h.header.start ∨ h.payload.stop ≤ f.header.start)

end Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain
