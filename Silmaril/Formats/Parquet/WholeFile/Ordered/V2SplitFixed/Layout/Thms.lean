module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Layout.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Thms
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Layout.Column
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Layout.File

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed

namespace Layout

open Snapshot.FlatInt32Dictionary.V2.Layout (Advertises Accounted)
open RecursiveSchema.Repeated.Chunk (storedChunkBytes rawChunkBytes)
open ByteStreamSplitPage.V2Fixed (FrameSlots Lanes)
open Int32ByteArrayGroup.V2Plain (dataSpan)

variable {width : Nat} {layout : FlatColumn.Layout} {s : Bytes} {xs : List (Option Bytes)}

/-- Exactly W unpadded lanes follow the raw definition bytes. Nulls
contribute slots to the page counts and no bytes to the lanes. -/
theorem page_parts {l : ByteStreamSplitPage.Limits} {f : Page.Frame}
    (w : FrameSlots width l layout s f xs) :
    ∃ (i : Page.DataV2) (defs : Bytes) (raw : List UInt8),
      let cells := xs.filterMap id
      let size := defs.length + width * cells.length
      f.value.kind = .dataV2 i ∧ i.encoding = 9 ∧ i.repetitionBytes = 0 ∧ i.definitionBytes = defs.length ∧
      i.numValues = xs.length ∧ i.numRows = xs.length ∧
      i.numNulls = (xs.map Option.isSome).count false ∧ cells.length = i.numValues - i.numNulls ∧
      (layout = .required → i.numNulls = 0) ∧
      (0 < defs.length ↔ layout = .optional ∧ 0 < xs.length) ∧
      (∃ flat, layout.levels.layout? = some flat ∧ FlatPage.MaskWire flat xs.length defs (xs.map Option.isSome)) ∧
      (FlatColumn.frameBody s f).toList = defs.toList ++ raw ∧ Lanes width raw cells ∧
      f.value.compressedSize = size ∧ f.value.uncompressedSize = size :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Layout.page_parts w

/-- The independent chunk already witnesses every used encoding, including
RLE when there are positive optional slot counts. -/
theorem covered {k : Kind} {col : FlatColumn.Limits} {g : Footer.RowGroup} {m : Footer.ColumnMetadata}
    (w : Chunk col s k g m xs) : Covers k.layout g.numRows.toNat m.encodings :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Layout.covered w

/-- The data span is nonempty. Its original frames determine the exact
used tags and stored total. Codec 0 gives the same actual expanded extent. -/
theorem column_accounting {k : Kind} {l : Limits} {g : Footer.RowGroup} {c : Footer.ColumnChunk} {start : Nat}
    (bounds : Footer.ColumnBounds start c) (w : Chunk l.column s k g c.metadata xs) :
    ∃ p, Original l s start c p ∧ p.span = dataSpan c.metadata ∧ Extent k p.frames xs ∧
      c.metadata.totalCompressedSize = (storedChunkBytes p.frames : Int) ∧
      rawChunkBytes p.frames = storedChunkBytes p.frames ∧
      (∀ codes, Covers k.layout g.numRows.toNat codes ↔ ∀ f ∈ p.frames, Advertises codes f) ∧
      (Declared k.layout g.numRows.toNat c.metadata ↔ Accounted c.metadata p.frames) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Layout.column bounds w

variable {fs : List Page.Frame}

/-- Required slots occupy exactly W bytes each beyond the headers. -/
theorem Extent.required (e : Extent ⟨.required, width⟩ fs xs) :
    definitions fs = 0 ∧ storedChunkBytes fs = headers fs + width * xs.length := by
  have zero : definitions fs = 0 := Nat.eq_zero_of_not_pos (by simp [e.2.2.1])
  exact ⟨zero, by rw [e.2.1, zero, Nat.add_zero, e.2.2.2 rfl]⟩

/-- A nonempty all-null optional column has definitions and no value bytes. -/
theorem Extent.all_null (e : Extent ⟨.optional, width⟩ fs xs) (pos : 0 < xs.length) (nulls : xs.filterMap id = []) :
    0 < definitions fs ∧ storedChunkBytes fs = headers fs + definitions fs :=
  ⟨e.2.2.1.mpr ⟨rfl, pos⟩, by simp [e.2.1, nulls]⟩

/-- A zero-slot chain contributes only its original Compact headers. -/
theorem Extent.empty (e : Extent ⟨layout, width⟩ fs []) :
    definitions fs = 0 ∧ storedChunkBytes fs = headers fs := by
  have zero : definitions fs = 0 := Nat.eq_zero_of_not_pos (by simp [e.2.2.1])
  exact ⟨zero, by simp [e.2.1, zero]⟩

variable {l : Limits} {r : Root} (f : File l r)

/-- Every original chain at this group and leaf has the witnessed slot split
and extent, including the chain in a local layout certificate. -/
theorem column_extent {j : Nat} (hj : j < f.metadata.rowGroups.length)
    (i : Fin f.schema.width) {c : Footer.ColumnChunk} (loc : f.metadata.rowGroups[j].columns[i.val]? = some c)
    {p : WholeFile.Ordered.Codec.V2Plain.Layout.Chunk} (orig : Original l f.bytes f.footer.start c p) :
    let xs := (f.groups[j]'(f.ordered.length_eq ▸ hj)).values i
    Extent (f.schema.kind i).2 p.frames xs ∧
      ∃ parts, List.Forall₂ (FrameSlots (f.schema.kind i).2.width (pageLimits l.column)
        (f.schema.kind i).2.layout f.bytes) p.frames parts ∧ xs = parts.flatten :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Layout.column_extent f hj i loc orig

/-- With independent geometry, both footer sizes equal the original header,
definition and present-value bytes at this ordinal. The column declaration includes
every tag used by these frames. -/
theorem column_totals (geo : f.Geometry) {j : Nat} (hj : j < f.metadata.rowGroups.length)
    (i : Fin f.schema.width) {c : Footer.ColumnChunk} (loc : f.metadata.rowGroups[j].columns[i.val]? = some c)
    {p : WholeFile.Ordered.Codec.V2Plain.Layout.Chunk} (orig : Original l f.bytes f.footer.start c p) :
    let xs := (f.groups[j]'(f.ordered.length_eq ▸ hj)).values i
    let size := headers p.frames + definitions p.frames + (f.schema.kind i).2.width * (xs.filterMap id).length
    Accounted c.metadata p.frames ∧
      c.metadata.totalCompressedSize = (size : Int) ∧ c.metadata.totalUncompressedSize = (size : Int) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Layout.column_totals f geo hj i loc orig

/-- Sum once per original ordinal. Each summand uses that schema leaf's
signed type_length and counts present cells only. -/
theorem group_totals (geo : f.Geometry) {j : Nat} (hj : j < f.metadata.rowGroups.length) :
    let g := f.metadata.rowGroups[j]
    let batch := f.groups[j]'(f.ordered.length_eq ▸ hj)
    ∃ parts : Fin f.schema.width → WholeFile.Ordered.Codec.V2Plain.Layout.Chunk,
      let total := (List.ofFn fun i =>
        (↑(headers (parts i).frames + definitions (parts i).frames +
          (f.schema.kind i).2.width * ((batch.values i).filterMap id).length) : Int)).sum
      (∀ i, (f.metadata.schema[i.val + 1]?).bind (·.typeLength) = some ((f.schema.kind i).2.width : Int) ∧
        ∃ c, g.columns[i.val]? = some c ∧ Original l f.bytes f.footer.start c (parts i) ∧
          Accounted c.metadata (parts i).frames) ∧
      g.totalByteSize = total ∧ (g.totalCompressedSize = none ∨ g.totalCompressedSize = some total) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Layout.group_totals f geo hj

end Layout

variable {l : Limits} {r : Root} (f : File l r)

/-- On independently witnessed bytes the additional check compares only the
original footer. It does not call the source event reader. -/
theorem File.check_footer :
    Layout.check l f.schema f.bytes = Layout.footerOK f.schema f.footer.start f.metadata.rowGroups :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Layout.check_footer f

/-- The separate check decides layout of the complete independent page chains. -/
theorem File.layout_iff : Layout.check l f.schema f.bytes = true ↔ f.LocalLayout :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Layout.layout_iff f

/-- With no groups there are no declarations or spans to compare. -/
theorem File.layout_empty (h : f.metadata.rowGroups = []) : f.LocalLayout := by
  apply f.layout_iff.mp
  simp [f.check_footer, h, Layout.footerOK, V2Float.Layout.footerOK, Codec.V2Plain.Layout.spans]

/-- The check is decidable from additional independent footer geometry. -/
theorem File.geometry_iff : f.Geometry ↔ Layout.check l f.schema f.bytes = true :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Layout.geometry_iff f

/-- The independent numeric and geometric conditions are exactly the
original-frame certificate on witnessed files, for either root grammar. -/
theorem File.geometry_layout_iff : f.Geometry ↔ f.LocalLayout :=
  f.geometry_iff.trans f.layout_iff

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

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed
