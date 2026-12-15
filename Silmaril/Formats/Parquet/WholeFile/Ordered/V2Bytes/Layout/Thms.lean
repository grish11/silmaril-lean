module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.Layout.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.Thms
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.Layout.Column
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.Layout.File

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes

namespace Layout

open Snapshot.FlatInt32Dictionary.V2.Layout (Advertises Accounted)
open RecursiveSchema.Repeated.Chunk (storedChunkBytes rawChunkBytes)
open DeltaPage.V2Bytes (FrameSlots)
open Int32ByteArrayGroup.V2Plain (dataSpan)

variable {layout : FlatColumn.Layout} {s : Bytes} {xs : List (Option Bytes)}

/-- Body sizes count raw levels, both packed streams and the suffix payload
once. Copied predecessor bytes only affect the reconstruction budget. -/
theorem page_parts {l : DeltaPage.Limits} {f : Page.Frame}
    (w : FrameSlots l layout s f xs) :
    ∃ (i : Page.DataV2) (defs : Bytes) (p k : DeltaBinaryPacked.Stream) (suffixes : List Bytes),
      let payload := suffixes.flatMap Bytes.toList
      let raw := p.wire ++ (k.wire ++ payload)
      let size := defs.length + p.wire.length + k.wire.length + payload.length
      f.value.kind = .dataV2 i ∧ i.encoding = 7 ∧ i.repetitionBytes = 0 ∧ i.definitionBytes = defs.length ∧
      (0 < defs.length ↔ layout = .optional ∧ 0 < xs.length) ∧
      (FlatColumn.frameBody s f).toList = defs.toList ++ raw ∧
      0 < p.wire.length ∧ 0 < k.wire.length ∧
      DeltaByteArray.Streams l.byteArray (xs.filterMap id).length raw p k suffixes ∧
      DeltaByteArray.Reconstruction l.byteArray.valueBytes l.byteArray.decodedBytes .empty
        (p.reconstruct .int32) suffixes (xs.filterMap id) ∧
      f.value.compressedSize = size ∧ f.value.uncompressedSize = size :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.Layout.page_parts w

/-- The strict data span is nonempty. Its original frames determine the exact
used tags and stored total. Codec 0 gives the same actual expanded extent. -/
theorem column_accounting {l : Limits} {g : Footer.RowGroup} {c : Footer.ColumnChunk} {start : Nat}
    (bounds : Footer.ColumnBounds start c) (w : DeltaPage.V2Bytes.Chunk l.column l.delta s layout g c.metadata xs) :
    ∃ p, Original l s start c p ∧ p.span = dataSpan c.metadata ∧
      c.metadata.totalCompressedSize = (storedChunkBytes p.frames : Int) ∧
      rawChunkBytes p.frames = storedChunkBytes p.frames ∧
      (∀ codes, Covers layout g.numRows.toNat codes ↔ ∀ f ∈ p.frames, Advertises codes f) ∧
      (Declared layout g.numRows.toNat c.metadata ↔ Accounted c.metadata p.frames) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.Layout.column bounds w

end Layout

variable {l : Limits} {r : Root} (f : File l r)

/-- On independently witnessed bytes the additional check compares only the
original footer. It does not call the source event reader. -/
theorem File.check_footer :
    Layout.check l f.schema f.bytes = Layout.footerOK f.schema f.footer.start f.metadata.rowGroups :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.Layout.check_footer f

/-- The separate check decides layout of the complete independent page chains. -/
theorem File.layout_iff : Layout.check l f.schema f.bytes = true ↔ f.LocalLayout :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.Layout.layout_iff f

/-- With no groups there are no declarations or spans to compare. -/
theorem File.layout_empty (h : f.metadata.rowGroups = []) : f.LocalLayout := by
  apply f.layout_iff.mp
  simp [f.check_footer, h, Layout.footerOK, Codec.V2Plain.Layout.spans]

/-- The check is decidable from additional independent footer geometry. -/
theorem File.geometry_iff : f.Geometry ↔ Layout.check l f.schema f.bytes = true :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.Layout.geometry_iff f

/-- Independent metadata conditions suffice for the check, full original-frame
certificate and exact ordered source. No reader or checker success is assumed. -/
theorem File.layout_eos (h : f.Geometry) :
    Layout.check l f.schema f.bytes = true ∧ f.LocalLayout ∧
    f.groups.map (·.rowCount) = f.metadata.rowGroups.map (·.numRows.toNat) ∧
    f.metadata.numRows = (f.denote.rows.length : Int) ∧
    readAll l f.schema f.bytes = .ok ⟨f.schema, ⟨f.groups, .eos⟩⟩ ∧
    (readAll l f.schema f.bytes).collect = .ok ⟨f.denote, .eos⟩ :=
  let ok := f.geometry_iff.mp h
  ⟨ok, f.layout_iff.mp ok, f.counts.1, f.counts.2, f.readAll_eos⟩

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes
