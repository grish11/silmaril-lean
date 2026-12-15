module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Layout.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Thms
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd.Layout.Thms
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Layout.File

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw

open Snapshot.FlatInt32Dictionary.V2.Layout (Accounted)
open Int32ByteArrayGroup.V2Plain (dataSpan)
open Page.HeaderWire (ChunkFrames WireFrame)
open ByteStreamSplitPage.V2Int64.Lz4Raw (FrameSlots)

namespace Layout

variable {l : Limits} {s : Bytes} {c : Footer.ColumnChunk} {start : Nat} {fs : List Page.Frame}

/-- A complete Compact chain and slot count on the original bounded data span
give a positive interval with at least one frame, even for zero rows. -/
theorem original (bounds : Footer.ColumnBounds start c) (dict : c.metadata.dictionaryPageOffset = none)
    (chain : ChunkFrames l.column.framing s (dataSpan c.metadata) fs)
    (count : (fs.map (FlatColumn.pageSlots ∘ Page.Frame.value)).sum = c.metadata.numValues.toNat) :
    Original l s start c ⟨dataSpan c.metadata, fs⟩ :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Layout.original bounds dict chain count

/-- Both declared body sizes include the raw definitions once. A raw page
has equal suffix lengths. Neither size asserts a successful expansion. -/
theorem page_sizes {lim : Page.Limits} {span : Footer.Span} {cursor : Nat}
    {a : Page.Frame} {i : Page.DataV2} (w : WireFrame lim s span cursor a)
    (kind : a.value.kind = .dataV2 i) (flat : i.repetitionBytes = 0) :
    a.value.compressedSize = i.definitionBytes + suffixes [a] ∧
      a.value.uncompressedSize = i.definitionBytes + expandedSuffixes [a] ∧
      (i.isCompressed = false → suffixes [a] = expandedSuffixes [a]) :=
  Zstd.Layout.page_sizes w kind flat

/-- The prefix and stored suffix are exact slices of the original body. -/
theorem page_slice {lim : Page.Limits} {span : Footer.Span} {cursor : Nat}
    {a : Page.Frame} {i : Page.DataV2} (w : WireFrame lim s span cursor a) (bound : span.stop ≤ s.length)
    (kind : a.value.kind = .dataV2 i) (flat : i.repetitionBytes = 0) :
    let body := (FlatColumn.frameBody s a).toList
    (body.take i.definitionBytes).length = i.definitionBytes ∧
      (body.drop i.definitionBytes).length = suffixes [a] :=
  Zstd.Layout.page_slice w bound kind flat

/-- Stored size follows from the span. The remaining comparisons are the
used encoding tags and header-inclusive declared expanded size. -/
theorem column_parts {p : WholeFile.Ordered.Codec.V2Plain.Layout.Chunk}
    (orig : Original l s start c p) (split : ∀ f ∈ p.frames, Split f) :
    let baseBytes := headers p.frames + definitions p.frames
    c.metadata.totalCompressedSize = (↑(baseBytes + suffixes p.frames) : Int) ∧
    (Accounted c.metadata p.frames ↔ 9 ∈ c.metadata.encodings ∧
      (0 < definitions p.frames → 3 ∈ c.metadata.encodings) ∧
      c.metadata.totalUncompressedSize = (↑(baseBytes + expandedSuffixes p.frames) : Int)) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Layout.column_parts orig split

/-- Additional original mask and suffix evidence determines the present-word
extent. Zero slots use no definitions. All-null pages have no expanded lanes. -/
theorem slots {layout : FlatColumn.Layout} {parts : List (List (Option Int64))}
    (pages : List.Forall₂ (FrameSlots (pageLimits l.column) layout s) fs parts) :
    (∀ f ∈ fs, Split f) ∧ (fs.map (FlatColumn.pageSlots ∘ Page.Frame.value)).sum = parts.flatten.length ∧
      expandedSuffixes fs = 8 * (parts.flatten.filterMap id).length ∧
      (0 < definitions fs ↔ layout = .optional ∧ 0 < parts.flatten.length) ∧
      (layout = .required → (parts.flatten.filterMap id).length = parts.flatten.length) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Layout.slots pages

/-- Source budgets beyond snapshot opening and framing are irrelevant to layout. -/
theorem check_limits (a b : Limits) (sn : a.snapshot = b.snapshot) (pg : a.column.framing = b.column.framing)
    (schema : Schema) (bytes : Bytes) : check a schema bytes = check b schema bytes := by
  unfold check groupsOK Snappy.Layout.columnOK
  rw [sn, pg]

end Layout

open Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Layout (Original Split check groupsOK headers definitions suffixes expandedSuffixes)
variable {l : Limits} {r : Root} (o : Origin l r)

/-- Opening and binding follow from either independent root grammar. -/
theorem Origin.check_groups :
    check l o.schema o.bytes = groupsOK l o.bytes o.footer.start o.metadata.rowGroups :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Layout.check_groups o

/-- On independent codec-7 chains the numeric conditions, the additional check
and the ordered original-frame certificate agree. No slot witness is needed. -/
theorem Origin.layout_iff (chains : o.Chains) :
    (o.Geometry ↔ check l o.schema o.bytes = true) ∧
      (check l o.schema o.bytes = true ↔ o.LocalLayout) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Layout.equivalence o chains

/-- Exact used tags and both byte totals at each original group and leaf ordinal. -/
theorem Origin.column_totals (cert : o.LocalLayout) (j : Nat) (hj : j < o.metadata.rowGroups.length)
    (i : Fin o.schema.width) :
    let g := o.metadata.rowGroups[j]
    ∃ c p, g.columns[i.val]? = some c ∧ c.metadata.pathInSchema = [(o.schema.kind i).1] ∧
      c.metadata.physicalType = .int64 ∧ c.metadata.codec = 7 ∧ c.metadata.numValues = g.numRows ∧
      Original l o.bytes o.footer.start c p ∧ p.span = dataSpan c.metadata ∧
      (∀ a ∈ p.frames, Split a) ∧ 9 ∈ c.metadata.encodings ∧
      (0 < definitions p.frames → 3 ∈ c.metadata.encodings) ∧
      c.metadata.totalCompressedSize = (↑(headers p.frames + definitions p.frames + suffixes p.frames) : Int) ∧
      c.metadata.totalUncompressedSize = (↑(headers p.frames + definitions p.frames + expandedSuffixes p.frames) : Int) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Layout.column_totals o cert j hj i

/-- Each group's expanded total is required. Its stored total, if supplied,
matches the sum over column positions. All local spans are pairwise separate
as half-open intervals, including spans in different groups. -/
theorem Origin.totals_and_separation (cert : o.LocalLayout) :
    (∀ g ∈ o.metadata.rowGroups, Codec.V2Plain.Layout.GroupTotals g) ∧
      Codec.V2Plain.Layout.DisjointChunks o.footer.start o.metadata.rowGroups :=
  let eq := o.layout_iff cert.1
  (eq.1.mpr (eq.2.mpr cert)).2

/-- With no groups the two totals and separation conditions are vacuous. -/
theorem Origin.layout_empty (h : o.metadata.rowGroups = []) : o.LocalLayout := by
  have chains : o.Chains := by simp [Origin.Chains, h]
  apply (o.layout_iff chains).2.mp
  simp [o.check_groups, h, groupsOK, Codec.V2Plain.Layout.spans]

variable (f : File l r)

/-- Full independent source evidence supplies the weaker framing premises. -/
theorem File.chains : f.toOrigin.Chains :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Layout.chains f

/-- The same positional chain with separately witnessed slots has eight expanded
bytes per present signed word. This refinement is independent of layout totals. -/
theorem File.column_values {j : Nat} (hj : j < f.metadata.rowGroups.length)
    (i : Fin f.schema.width) {c : Footer.ColumnChunk} (loc : f.metadata.rowGroups[j].columns[i.val]? = some c)
    {p : WholeFile.Ordered.Codec.V2Plain.Layout.Chunk} (orig : Original l f.bytes f.footer.start c p) :
    let xs := (f.groups[j]'(f.ordered.length_eq ▸ hj)).values i
    expandedSuffixes p.frames = 8 * (xs.filterMap id).length ∧
      (0 < definitions p.frames ↔ (f.schema.kind i).2 = .optional ∧ 0 < xs.length) ∧
      ((f.schema.kind i).2 = .required → (xs.filterMap id).length = xs.length) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Layout.column_values f hj i loc orig

/-- With independent slots, the additional comparison decides their local layout. -/
theorem File.layout_iff : check l f.schema f.bytes = true ↔ f.toOrigin.LocalLayout :=
  (f.toOrigin.layout_iff f.chains).2

/-- Geometry and source admission are separate premises for joint success. -/
theorem File.layout_eos (geo : f.toOrigin.Geometry) (admit : f.admitted) :
    check l f.schema f.bytes = true ∧ f.toOrigin.LocalLayout ∧
      readAll l f.schema f.bytes = .ok ⟨f.schema, ⟨f.groups, .eos⟩⟩ :=
  let ok := (f.toOrigin.layout_iff f.chains).1.mp geo
  ⟨ok, f.layout_iff.mp ok, (f.readAll_eos admit).1⟩

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw
