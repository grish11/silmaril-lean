module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Layout.ExampleBytes
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Layout.Thms
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Layout.Footer
import all Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Fixture
import all Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.File
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Examples
import Silmaril.Formats.Parquet.Snapshot.Footer.Thms
import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Compatible.Thms
import all Silmaril.Formats.Parquet.FlatColumn.Defs

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Layout.Fixture

open Silmaril.Formats Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Examples
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Layout.Examples
open Page.HeaderWire

private theorem framed (stored b : Bool) :
    ChunkFrames limits.column.framing (shortSource stored) ⟨offset b, offset b + 42⟩ [frame b false] := by
  refine ⟨Nat.le_add_right .., ?_, Nat.le_refl _, .cons ⟨?_, ?_, Nat.le_refl _⟩ (.nil _)⟩
  · rw [← (fileFramed stored).stop]; cases b <;> decide
  · cases b <;> constructor <;> decide
  · simp only [sourceSlice, shortSource, source, Bytes.toList_ofList]
    cases b <;> cases stored <;> exact V2SplitInt64.Fixture.compact false

private theorem same_body (stored b : Bool) :
    FlatColumn.frameBody (shortSource stored) (frame b false) = FlatColumn.frameBody (source false) (frame b false) := by
  apply Bytes.ext
  simp only [FlatColumn.frameBody, Footer.fileBytes, Bytes.toList, ByteArray.data_extract,
    Array.toList_extract, List.extract_eq_take_drop]
  change sourceSlice (shortSource stored) (offset b + 24) (offset b + 42) =
    sourceSlice (source false) (offset b + 24) (offset b + 42)
  simp only [sourceSlice, shortSource, source, Bytes.toList_ofList]
  cases b <;> cases stored <;> rfl

private theorem ordered (stored b : Bool) :
    GroupWire limits (shortSource stored) schema (reportedGroup stored b) (batch b) := by
  have page : ByteStreamSplitPage.V2Int64.FrameSlots (pageLimits limits.column)
      .optional (shortSource stored) (frame b false) (slots b) := by
    have orig := V2SplitInt64.Fixture.page b false (by simp)
    refine ⟨?_, orig.width, orig.values, orig.bytes⟩
    unfold ByteStreamSplitPage.V2Float.Sections
    rw [same_body]
    exact orig.sections
  refine ⟨rfl, Nat.le_refl _, ?_⟩
  intro i
  have zero : i.val = 0 := Nat.lt_one_iff.mp i.isLt
  refine ⟨chunk b, by rw [zero]; rfl, rfl, rfl, by simp [chunk], by simp [chunk], rfl, rfl,
    Int.le_refl _, Int.le_refl _, Nat.le_refl _, rfl, [frame b false], [slots b], ?_,
    .cons page .nil, rfl⟩
  cases b <;> exact framed stored _

private def changed (stored : Bool) : File limits .compatible where
  bytes := shortSource stored
  footer := ⟨88, 263⟩
  metadata := shortMetadata stored
  framed := fileFramed stored
  wire := by
    rw [show Footer.footerLength (shortSource stored) = 175 from (fileFramed stored).width.symm]
    exact fileWire stored
  valid := by
    have v := V2SplitInt64.Fixture.valid
    refine ⟨v.version, v.depthFits, v.schema, rfl, ?_⟩
    intro g hg
    simp only [shortMetadata, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact v.groups (rg false) (by simp [metadata])
    · obtain ⟨rows, _, paths, bounds⟩ := v.groups (rg true) (by simp [metadata])
      exact ⟨rows, by cases stored <;> decide, paths, bounds⟩
  schema := schema
  leaves := V2SplitInt64.Fixture.writer.leaves
  groups := [batch false, batch true]
  ordered := .cons (ordered stored false) (.cons (ordered stored true) .nil)

public theorem original :
    (∃ f : File limits .compatible, f.bytes = source false ∧ f.metadata = metadata ∧ f.Geometry ∧ f.LocalLayout) ∧
    Layout.check limits schema (source false) = true ∧
    readAll limits schema (source false) = .ok ⟨schema, ⟨[batch false, batch true], .eos⟩⟩ := by
  let f := V2SplitInt64.Fixture.writer
  have geometry : f.Geometry := by
    rw [f.geometry_iff, f.check_footer]
    change Layout.footerOK schema 88 [rg false, rg true] = true
    decide +kernel
  obtain ⟨ok, layout, _, _, events, _⟩ := f.layout_eos geometry
  exact ⟨⟨f, rfl, rfl, geometry, layout⟩, ok, events⟩

public theorem wrong_total (stored : Bool) :
    (shortSource stored).toList = (source false).toList.set (if stored then 221 else 215) 82 ∧
    (∃ f : File limits .compatible, f.bytes = shortSource stored ∧ f.metadata = shortMetadata stored ∧ ¬ f.LocalLayout) ∧
    Layout.check limits schema (shortSource stored) = false ∧
    readAll limits schema (shortSource stored) = readAll limits schema (source false) := by
  let f := changed stored
  have no : Layout.check limits f.schema f.bytes = false := by
    rw [f.check_footer]
    change Layout.footerOK schema 88 [rg false, reportedGroup stored true] = false
    cases stored <;> decide +kernel
  exact ⟨Bytes.toList_ofList _, ⟨f, rfl, rfl, by rw [← f.layout_iff, no]; decide⟩,
    no, f.readAll_eos.1.trans original.2.2.symm⟩

public theorem bad_lanes :
    Layout.check limits schema (source true) = true ∧
    readAll limits schema (source true) = .ok ⟨schema, ⟨[batch false],
      .readError (.decode 1 (.column (.page 1 0 "i" 0 46 (.decode (.split (.scalar .truncated))))))⟩⟩ := by
  refine ⟨?_, Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Examples.later_error⟩
  have framing := V2SplitInt64.Fixture.fileFramed true
  have wire := Footer.Wire.Compatible.readMetadataPrefix (V2SplitInt64.Fixture.fileWire true)
  rw [← show Footer.footerLength (source true) = 175 from framing.width.symm] at wire
  obtain ⟨s, checked, _, extent, md⟩ := Snapshot.check_flat_typed (limits := limits.snapshot)
    (Failure := Error) framing wire V2SplitInt64.Fixture.valid
  have binds : bindLeaves s schema = .ok (bindingAt V2SplitInt64.Fixture.writer md) :=
    bound V2SplitInt64.Fixture.writer md
  simp only [Layout.check, checked, binds, extent, md]
  exact V2SplitInt64.Fixture.writer.check_footer.symm.trans original.2.1

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Layout.Fixture
