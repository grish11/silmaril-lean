module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd.Layout.ExampleBytes
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd.Layout.Thms
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd.Layout.Footer
import all Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd.Fixture
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd.Examples
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms
import all Silmaril.Formats.Parquet.FlatColumn.Defs

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd.Layout.Fixture

open Silmaril.Formats Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd.Examples
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd.Layout.Examples
open WholeFile.Ordered.V2SplitInt64 (pageLimits)
open Page.HeaderWire

private theorem framed (compressed b : Bool) :
    ChunkFrames limits.column.framing (shortSource compressed) ⟨offset b, offset b + stored b⟩ [frame b false] := by
  refine ⟨Nat.le_add_right .., ?_, Nat.le_refl _, .cons ⟨?_, ?_, by cases b <;> decide⟩ (by cases b <;> exact .nil _)⟩
  · rw [← (fileFramed compressed).stop]; cases b <;> decide
  · cases b <;> constructor <;> decide
  · have orig := (V2SplitInt64.Zstd.Fixture.first false).1.2.2.2
    cases orig with | cons here next =>
    have hdr := here.headerWire
    simp only [sourceSlice, shortSource, source, ByteStreamSplitPage.V2Int64.Zstd.Examples.source,
      Bytes.toList_ofList] at hdr ⊢
    cases b
    · cases compressed <;> exact hdr
    · cases compressed <;> exact V2SplitInt64.Zstd.Fixture.compact false

private theorem same_body (compressed b : Bool) :
    FlatColumn.frameBody (shortSource compressed) (frame b false) = FlatColumn.frameBody (source false) (frame b false) := by
  apply Bytes.ext
  simp only [FlatColumn.frameBody, Footer.fileBytes, Bytes.toList, ByteArray.data_extract,
    Array.toList_extract, List.extract_eq_take_drop]
  change sourceSlice (shortSource compressed) (frame b false).payload.start (frame b false).payload.stop =
    sourceSlice (source false) (frame b false).payload.start (frame b false).payload.stop
  simp only [sourceSlice, shortSource, source, ByteStreamSplitPage.V2Int64.Zstd.Examples.source, Bytes.toList_ofList]
  cases b <;> cases compressed <;> rfl

private theorem ordered (compressed b : Bool) :
    GroupWire limits (shortSource compressed) schema (reportedGroup compressed b) (batch b) := by
  have page : ByteStreamSplitPage.V2Int64.Zstd.FrameSlots limits.page.compression (pageLimits limits.column)
      .optional (shortSource compressed) (frame b false) (slots b) := by
    have orig : ByteStreamSplitPage.V2Int64.Zstd.FrameSlots limits.page.compression (pageLimits limits.column)
        .optional (source false) (frame b false) (slots b) := by
      cases b
      · exact (V2SplitInt64.Zstd.Fixture.first false).2
      · exact ⟨⟨raw true, V2SplitInt64.Zstd.Fixture.sections false, V2SplitInt64.Zstd.Fixture.laneOrder⟩,
          by decide, by decide, by decide⟩
    refine ⟨?_, orig.width, orig.values, orig.bytes⟩
    unfold ByteStreamSplitPage.V2Int64.Zstd.Sections
    rw [same_body]
    exact orig.sections
  refine ⟨by cases b <;> rfl, by cases b <;> decide, ?_⟩
  intro i
  have zero : i.val = 0 := Nat.lt_one_iff.mp i.isLt
  refine ⟨chunk b, by rw [zero]; rfl, rfl, rfl, by simp [chunk], by simp [chunk], rfl, rfl,
    by cases b <;> decide, by cases b <;> decide, by cases b <;> cases compressed <;> decide, by cases b <;> rfl,
    [frame b false], [slots b], ?_, .cons page .nil, ?_, by cases b <;> rfl⟩
  · cases b <;> exact framed compressed _
  · intro f mem
    cases List.mem_singleton.mp mem
    cases b <;> decide

private def changed (compressed : Bool) : File limits .compatible where
  bytes := shortSource compressed
  footer := ⟨95, 270⟩
  metadata := shortMetadata compressed
  framed := fileFramed compressed
  wire := by
    rw [show Footer.footerLength (shortSource compressed) = 175 from (fileFramed compressed).width.symm]
    exact fileWire compressed
  valid := by
    have v := V2SplitInt64.Zstd.Fixture.valid
    refine ⟨v.version, v.depthFits, v.schema, rfl, ?_⟩
    intro g hg
    simp only [shortMetadata, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact v.groups (rg false) (by simp [metadata])
    · obtain ⟨rows, _, paths, bounds⟩ := v.groups (rg true) (by simp [metadata])
      exact ⟨rows, by cases compressed <;> decide, paths, bounds⟩
  schema := schema
  leaves := V2SplitInt64.Zstd.Fixture.writer.leaves
  groups := [batch false, batch true]
  ordered := .cons (ordered compressed false) (.cons (ordered compressed true) .nil)

private def part (b bad : Bool) : WholeFile.Ordered.Codec.V2Plain.Layout.Chunk :=
  ⟨⟨offset b, offset b + stored b⟩, [frame b (b && bad)]⟩

private theorem chain (b bad : Bool) :
    Layout.Original limits (source bad) 95 (chunk b) (part b bad) := by
  refine ⟨⟨by cases b <;> rfl, ?_⟩, ?_⟩
  · cases b
    · exact (V2SplitInt64.Zstd.Fixture.first bad).1
    · exact V2SplitInt64.Zstd.Fixture.framed bad
  · cases b <;> cases bad <;> decide

private theorem columns (b bad : Bool) : WholeFile.Ordered.V2SplitInt64.Snappy.Layout.columnOK (Layout.framing limits.column.framing) (source bad) 95 (chunk b) = true := by
  have h := chain b bad
  simp only [WholeFile.Ordered.V2SplitInt64.Snappy.Layout.columnOK, h.1.1, Page.HeaderWire.readChunk_wire h.1.2]
  cases b <;> cases bad <;> decide +kernel

private theorem totals (bad : Bool) : Layout.groupsOK limits (source bad) 95 metadata.rowGroups = true := by
  simp only [Layout.groupsOK, WholeFile.Ordered.V2SplitInt64.Snappy.Layout.groupsOK, metadata, rg, List.all_cons, List.all_nil, columns, Bool.and_true]
  decide +kernel

public theorem positions :
    Layout.groupsOK limits (source false) 95 [{ rg true with totalCompressedSize := none }, rg false] = true ∧
    Layout.groupsOK limits (source false) 95 [rg false, rg false] = false := by
  simp only [Layout.groupsOK, WholeFile.Ordered.V2SplitInt64.Snappy.Layout.groupsOK, rg, List.all_cons, List.all_nil, columns, Bool.and_true]
  decide +kernel

public theorem original :
    (∃ f : File limits .compatible, f.bytes = source false ∧ f.metadata = metadata ∧
      f.schema = schema ∧ f.toOrigin.Geometry ∧ f.toOrigin.LocalLayout) ∧
    Layout.check limits schema (source false) = true ∧
    readAll limits schema (source false) = .ok ⟨schema, ⟨[batch false, batch true], .eos⟩⟩ := by
  let f := V2SplitInt64.Zstd.Fixture.writer
  have geometry : f.toOrigin.Geometry := by
    rw [(f.toOrigin.layout_iff f.chains).1, f.toOrigin.check_groups]
    exact totals false
  obtain ⟨ok, layout, events⟩ := f.layout_eos geometry (V2SplitInt64.Zstd.Fixture.fits false)
  exact ⟨⟨f, rfl, rfl, rfl, geometry, layout⟩, ok, events⟩

public theorem wrong_total (compressed : Bool) :
    (shortSource compressed).toList = (source false).toList.set (if compressed then 228 else 222) 82 ∧
    (∃ f : File limits .compatible, f.bytes = shortSource compressed ∧ f.metadata = shortMetadata compressed ∧
      f.schema = schema ∧ ¬ f.toOrigin.LocalLayout) ∧
    Layout.check limits schema (shortSource compressed) = false ∧
    readAll limits schema (shortSource compressed) = readAll limits schema (source false) := by
  let f := changed compressed
  have no : Layout.check limits f.schema f.bytes = false := by
    apply Bool.eq_false_iff.mpr
    intro ok
    have group := ((f.toOrigin.layout_iff f.chains).1.mpr ok).2.1 (reportedGroup compressed true) (by simp [f, changed, shortMetadata])
    cases compressed <;> simp [WholeFile.Ordered.Codec.V2Plain.Layout.GroupTotals, reportedGroup, rg,
      chunk, stored, expanded] at group
  have admit : f.admitted := by
    refine ⟨?_, by cases compressed <;> decide⟩
    change (shortSource compressed).length ≤ limits.maxFileBytes
    rw [← (fileFramed compressed).stop]
    decide
  exact ⟨Bytes.toList_ofList _, ⟨f, rfl, rfl, rfl, by rw [← f.layout_iff, no]; decide⟩,
    no, (f.readAll_eos admit).1.trans original.2.2.symm⟩

public theorem bad_certificate :
    ∃ o : Origin limits .compatible, o.bytes = source true ∧ o.metadata = metadata ∧
      o.schema = schema ∧ o.Geometry ∧ o.LocalLayout := by
  let o := V2SplitInt64.Zstd.Fixture.origin true
  have split (b : Bool) : ∀ a ∈ (part b true).frames, Layout.Split a := by
    intro a ha
    cases List.mem_singleton.mp ha
    cases b <;> exact ⟨rfl, _, rfl, rfl, rfl, rfl⟩
  have chains : o.Chains := by
    intro g hg c hc
    change g ∈ [rg false, rg true] at hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> cases List.mem_singleton.mp hc
    all_goals exact ⟨rfl, rfl, rfl, rfl, _, chain _ true, split _⟩
  have eq := o.layout_iff chains
  have ok : Layout.check limits o.schema o.bytes = true := o.check_groups.trans (totals true)
  exact ⟨o, rfl, rfl, rfl, eq.1.mpr ok, eq.2.mp ok⟩

public theorem bad_lanes :
    Layout.check limits schema (source true) = true ∧
    readAll limits schema (source true) = .ok ⟨schema, ⟨[batch false],
      .readError (.decode 1 (.column (.page 1 0 "i" 0 53 (.decode (.scalar .truncated)))))⟩⟩ := by
  refine ⟨?_, Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd.Examples.later_error⟩
  obtain ⟨o, bytes, _, fields, _, cert⟩ := bad_certificate
  rw [← bytes, ← fields]
  exact (o.layout_iff cert.1).2.mpr cert

public theorem unwitnessed {r : WholeFile.Ordered.V2SplitInt64.Root} (f : File limits r)
    (fields : f.schema = schema) (same : f.bytes = source true) : False := by
  have err := (congrArg₂ (readAll limits) fields same).trans bad_lanes.2
  by_cases admit : f.admitted
  · have clash := (f.readAll_eos admit).1.symm.trans err
    cases congrArg (fun t => t.2.termination) (Except.ok.inj clash)
  · rw [f.over_budget limits rfl admit] at err
    cases err

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd.Layout.Fixture
