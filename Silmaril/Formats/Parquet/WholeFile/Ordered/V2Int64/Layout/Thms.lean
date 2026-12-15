module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Layout.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Thms
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Layout.Column
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Layout.File

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64

namespace Layout

open Snapshot.FlatInt32Dictionary.V2.Layout (Advertises Accounted)
open RecursiveSchema.Repeated.Chunk (storedChunkBytes rawChunkBytes)
open DeltaPage.V2Packed (FrameSlots)

variable {layout : FlatColumn.Layout} {s : Bytes} {xs : List (Option Int64)}

/-- Each body counts the raw levels and encoded delta stream once. A stream
with no present values still has a header. Required and zero-slot pages have no level bytes. -/
theorem page_parts {l : DeltaPage.Limits} {f : Page.Frame}
    (w : FrameSlots .int64 l layout s f xs) :
    ∃ (i : Page.DataV2) (defs : Bytes) (x : DeltaBinaryPacked.Stream),
      f.value.kind = .dataV2 i ∧ i.encoding = 5 ∧ i.repetitionBytes = 0 ∧ i.definitionBytes = defs.length ∧
      (0 < defs.length ↔ layout = .optional ∧ 0 < xs.length) ∧
      (FlatColumn.frameBody s f).toList = defs.toList ++ x.wire ∧
      0 < x.wire.length ∧ x.Valid .int64 l.binaryPacked (xs.filterMap id).length ∧ xs.filterMap id = x.reconstruct .int64 ∧
      f.value.compressedSize = defs.length + x.wire.length ∧ f.value.uncompressedSize = defs.length + x.wire.length :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Layout.page_parts w

/-- The strict data span is nonempty. Its original frames determine the exact
used tags and stored total. Codec 0 gives the same actual expanded extent. -/
theorem column_accounting {l : Limits} {g : Footer.RowGroup} {c : Footer.ColumnChunk} {start : Nat}
    (bounds : Footer.ColumnBounds start c) (w : Chunk l s layout g c.metadata xs)
    (rows : xs.length = g.numRows.toNat) :
    ∃ p, Original l s start c p ∧
      c.metadata.totalCompressedSize = (storedChunkBytes p.frames : Int) ∧
      rawChunkBytes p.frames = storedChunkBytes p.frames ∧
      (∀ codes, Covers layout g.numRows.toNat codes ↔ ∀ f ∈ p.frames, Advertises codes f) ∧
      (Declared layout g.numRows.toNat c.metadata ↔ Accounted c.metadata p.frames) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Layout.column bounds w rows

end Layout

variable {l : Limits} (f : File l)

/-- On independently witnessed bytes the additional check compares only the
original footer. It does not call the source event reader. -/
theorem File.check_footer :
    Layout.check l f.schema f.bytes = Layout.footerOK f.schema f.footer.start f.metadata.rowGroups :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Layout.check_footer f

/-- The separate check decides layout of the complete independent page chains. -/
theorem File.layout_iff : Layout.check l f.schema f.bytes = true ↔ f.LocalLayout :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Layout.layout_iff f

/-- With no groups there are no declarations or spans to compare. -/
theorem File.layout_empty (h : f.metadata.rowGroups = []) : f.LocalLayout := by
  apply f.layout_iff.mp
  simp [f.check_footer, h, Layout.footerOK, Codec.V2Plain.Layout.spans]

/-- Layout and ordered readback are distinct conclusions. -/
theorem File.layout_eos (ok : Layout.check l f.schema f.bytes = true) :
    f.LocalLayout ∧ readAll l f.schema f.bytes = .ok ⟨f.schema, ⟨f.groups, .eos⟩⟩ ∧
      (readAll l f.schema f.bytes).collect = .ok ⟨f.denote, .eos⟩ :=
  ⟨f.layout_iff.mp ok, f.readAll_eos⟩

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64
