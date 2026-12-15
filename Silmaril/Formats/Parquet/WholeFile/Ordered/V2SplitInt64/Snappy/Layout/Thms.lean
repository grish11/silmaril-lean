module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Layout.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Thms
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Layout.Column
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Layout.File

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy

namespace Layout

open Snapshot.FlatInt32Dictionary.V2.Layout (Advertises Accounted)
open RecursiveSchema.Repeated.Chunk (storedChunkBytes rawChunkBytes)
open ByteStreamSplitPage.V2Int64 (Lanes)
open ByteStreamSplitPage.V2Int64.Snappy (FrameSlots)
open Int32ByteArrayGroup.V2Plain (dataSpan)

variable {layout : FlatColumn.Layout} {s : Bytes} {xs : List (Option Int64)}

/-- Only the suffix expands. The raw definitions occur exactly once in both body sizes. -/
theorem page_parts {l : ByteStreamSplitPage.Limits} {f : Page.Frame}
    (w : FrameSlots l layout s f xs) :
    ∃ (i : Page.DataV2) (defs : Bytes) (encoded raw : List UInt8),
      let words := xs.filterMap id
      f.value.kind = .dataV2 i ∧ i.encoding = 9 ∧ i.repetitionBytes = 0 ∧ i.definitionBytes = defs.length ∧
      i.numValues = xs.length ∧ i.numRows = xs.length ∧
      i.numNulls = (xs.map Option.isSome).count false ∧ words.length = i.numValues - i.numNulls ∧
      (layout = .required → i.numNulls = 0) ∧
      (0 < defs.length ↔ layout = .optional ∧ 0 < xs.length) ∧
      (∃ flat, layout.levels.layout? = some flat ∧ FlatPage.MaskWire flat xs.length defs (xs.map Option.isSome)) ∧
      (FlatColumn.frameBody s f).toList = defs.toList ++ encoded ∧
      PageBody.Expands (if i.isCompressed then .snappy else .uncompressed) encoded raw ∧
      Lanes raw words ∧ (i.isCompressed = false → encoded = raw) ∧
      f.value.compressedSize = defs.length + encoded.length ∧
      f.value.uncompressedSize = defs.length + 8 * words.length :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Layout.page_parts w

/-- On the positive original span, tag coverage and the expanded-size comparison
complete the accounting. Stored size follows from the contiguous header and payload spans. -/
theorem column_accounting {l : Limits} {g : Footer.RowGroup} {c : Footer.ColumnChunk} {start : Nat}
    (bounds : Footer.ColumnBounds start c) (w : Chunk l.page l.column s layout g c.metadata xs) :
    ∃ p, Original l s start c p ∧ p.span = dataSpan c.metadata ∧ Extent layout p.frames xs ∧
      c.metadata.totalCompressedSize = (storedChunkBytes p.frames : Int) ∧
      (∀ codes, Covers layout g.numRows.toNat codes ↔ ∀ f ∈ p.frames, Advertises codes f) ∧
      (Covers layout g.numRows.toNat c.metadata.encodings ∧
        c.metadata.totalUncompressedSize = (rawChunkBytes p.frames : Int) ↔ Accounted c.metadata p.frames) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Layout.column bounds w

variable {fs : List Page.Frame}

/-- A required page chain uses no definition bytes and expands all slots. -/
theorem Extent.required (e : Extent .required fs xs) :
    definitions fs = 0 ∧ rawChunkBytes fs = headers fs + 8 * xs.length := by
  have zero : definitions fs = 0 := Nat.eq_zero_of_not_pos (by simp [e.levels])
  exact ⟨zero, by rw [e.expanded, zero, Nat.add_zero, e.present rfl]⟩

/-- All-null optional slots use definitions but contribute no expanded lane bytes. -/
theorem Extent.all_null (e : Extent .optional fs xs) (pos : 0 < xs.length) (nulls : xs.filterMap id = []) :
    0 < definitions fs ∧ rawChunkBytes fs = headers fs + definitions fs :=
  ⟨e.levels.mpr ⟨rfl, pos⟩, by simp [e.expanded, nulls]⟩

/-- At zero slots the expanded total counts only headers. Any stored
Snappy preamble still contributes to the stored total. -/
theorem Extent.empty (e : Extent layout fs []) :
    definitions fs = 0 ∧ rawChunkBytes fs = headers fs ∧ storedChunkBytes fs = headers fs + suffixes fs := by
  have zero : definitions fs = 0 := Nat.eq_zero_of_not_pos (by simp [e.levels])
  exact ⟨zero, by simp [e.expanded, zero], by simp [e.stored, zero]⟩

variable {l : Limits} {r : Root} (f : File l r)

/-- At this ordinal the layout chain is exactly the independently witnessed page sequence. -/
theorem column_extent {j : Nat} (hj : j < f.metadata.rowGroups.length)
    (i : Fin f.schema.width) {c : Footer.ColumnChunk} (loc : f.metadata.rowGroups[j].columns[i.val]? = some c)
    {p : WholeFile.Ordered.Codec.V2Plain.Layout.Chunk} (orig : Original l f.bytes f.footer.start c p) :
    let xs := (f.groups[j]'(f.ordered.length_eq ▸ hj)).values i
    Extent (f.schema.kind i).2 p.frames xs ∧
      ∃ parts, List.Forall₂ (FrameSlots (pageLimits l.column)
        (f.schema.kind i).2 f.bytes) p.frames parts ∧ xs = parts.flatten :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Layout.column_extent f hj i loc orig

/-- The original column declares every used tag and both distinct byte tallies. -/
theorem column_totals (geo : f.Geometry) {j : Nat} (hj : j < f.metadata.rowGroups.length)
    (i : Fin f.schema.width) {c : Footer.ColumnChunk} (loc : f.metadata.rowGroups[j].columns[i.val]? = some c)
    {p : WholeFile.Ordered.Codec.V2Plain.Layout.Chunk} (orig : Original l f.bytes f.footer.start c p) :
    let xs := (f.groups[j]'(f.ordered.length_eq ▸ hj)).values i
    let baseBytes := headers p.frames + definitions p.frames
    Accounted c.metadata p.frames ∧
      c.metadata.totalCompressedSize = (↑(baseBytes + suffixes p.frames) : Int) ∧
      c.metadata.totalUncompressedSize = (↑(baseBytes + 8 * (xs.filterMap id).length) : Int) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Layout.column_totals f geo hj i loc orig

variable {bytes : Bytes} {start : Nat} {gs : List Footer.RowGroup}

/-- A purely framed column needs no mask or value decoding for this comparison. -/
theorem columnOK_iff {c : Footer.ColumnChunk} {p : WholeFile.Ordered.Codec.V2Plain.Layout.Chunk}
    (orig : Original l bytes start c p) :
    columnOK l bytes start c = true ↔ Accounted c.metadata p.frames :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Layout.columnOK_iff orig

/-- Independent chains and width suffice even if a payload fails to decode. -/
theorem certificate_iff {n : Nat} (width : ∀ g ∈ gs, g.columns.length = n)
    (chains : ∀ g ∈ gs, ∀ c ∈ g.columns, ∃ p, Original l bytes start c p) :
    groupsOK l bytes start gs = true ↔ Certificate l bytes start gs :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Layout.certificate width chains

/-- Numeric and separation conditions on original chains require no ordered source read. -/
theorem geometry_iff (chains : ∀ g ∈ gs, ∀ c ∈ g.columns, ∃ p, Original l bytes start c p) :
    Geometry l bytes start gs ↔ groupsOK l bytes start gs = true :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Layout.geometry chains

end Layout

variable {l : Limits} {r : Root} (f : File l r)

/-- On independently witnessed bytes the additional check compares the footer
and original page headers. It does not call the source event reader. -/
theorem File.check_groups :
    Layout.check l f.schema f.bytes = Layout.groupsOK l f.bytes f.footer.start f.metadata.rowGroups :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Layout.check_groups f

/-- The separate check decides layout of the complete independent page chains. -/
theorem File.layout_iff : Layout.check l f.schema f.bytes = true ↔ f.LocalLayout :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Layout.layout_iff f

/-- With no groups there are no declarations or spans to compare. -/
theorem File.layout_empty (h : f.metadata.rowGroups = []) : f.LocalLayout := by
  apply f.layout_iff.mp
  simp [f.check_groups, h, Layout.groupsOK, Codec.V2Plain.Layout.spans]

/-- The check is decidable from independent frame and footer geometry. -/
theorem File.geometry_iff : f.Geometry ↔ Layout.check l f.schema f.bytes = true :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Layout.geometry_iff f

/-- The independent numeric and geometric conditions are exactly the
original-frame certificate on witnessed files, for either root grammar. -/
theorem File.geometry_layout_iff : f.Geometry ↔ f.LocalLayout :=
  f.geometry_iff.trans f.layout_iff

/-- Geometry plus independent source budget admission suffice for the check, full original-frame
certificate and exact ordered source. No reader or checker success is assumed. -/
theorem File.layout_eos (h : f.Geometry) (admit : f.admitted) :
    Layout.check l f.schema f.bytes = true ∧ f.LocalLayout ∧
    f.groups.map (·.rowCount) = f.metadata.rowGroups.map (·.numRows.toNat) ∧
    f.metadata.numRows = (f.denote.rows.length : Int) ∧
    readAll l f.schema f.bytes = .ok ⟨f.schema, ⟨f.groups, .eos⟩⟩ ∧
    (readAll l f.schema f.bytes).collect = .ok ⟨f.denote, .eos⟩ :=
  let ok := f.geometry_iff.mp h
  ⟨ok, f.layout_iff.mp ok, f.counts.1, f.counts.2, f.readAll_eos admit⟩

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy
