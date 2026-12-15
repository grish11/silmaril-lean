module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.ExampleBytes
public import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Fixed.Totals.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Layout.Thms
import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Fixed.Totals.Thms
import all Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Fixture
import all Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.File
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Examples
import all Silmaril.Formats.Parquet.FlatColumn.Defs

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Layout.Fixture

open Silmaril.Formats Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Examples
open Footer.Wire.Fixed.Totals
open Page.HeaderWire

private theorem framed (stored b : Bool) :
    ChunkFrames limits.column.framing (shortSource stored) ⟨offset b, offset b + 32⟩ [frame b false] := by
  refine ⟨Nat.le_add_right .., ?_, Nat.le_refl _, .cons ⟨?_, ?_, Nat.le_refl _⟩ (.nil _)⟩
  · rw [← (witness stored).1.stop]; cases b <;> decide
  · cases b <;> constructor <;> decide
  · simp only [sourceSlice, shortSource, source, Bytes.toList_ofList]
    cases b <;> cases stored <;> exact V2SplitFixed.Fixture.compact false

private theorem same_body (stored b : Bool) :
    FlatColumn.frameBody (shortSource stored) (frame b false) = FlatColumn.frameBody (source false) (frame b false) := by
  apply Bytes.ext
  simp only [FlatColumn.frameBody, Footer.fileBytes, Bytes.toList, ByteArray.data_extract,
    Array.toList_extract, List.extract_eq_take_drop]
  change sourceSlice (shortSource stored) (offset b + 24) (offset b + 32) =
    sourceSlice (source false) (offset b + 24) (offset b + 32)
  simp only [sourceSlice, shortSource, source, Bytes.toList_ofList]
  cases b <;> cases stored <;> rfl

private theorem ordered (stored b : Bool) :
    GroupWire limits (shortSource stored) schema (reportedGroup stored b) (batch b) := by
  have page : ByteStreamSplitPage.V2Fixed.FrameSlots 3 (pageLimits limits.column)
      .optional (shortSource stored) (frame b false) (slots b) := by
    have orig := V2SplitFixed.Fixture.page b false (by simp)
    refine ⟨?_, orig.widthCap, orig.values, orig.bytes⟩
    unfold ByteStreamSplitPage.V2Float.Sections
    rw [same_body]
    exact orig.sections
  refine ⟨rfl, Nat.le_refl _, ?_⟩
  intro i
  have zero : i.val = 0 := Nat.lt_one_iff.mp i.isLt
  refine ⟨chunk b, by rw [zero]; rfl, ⟨rfl, rfl, by simp [chunk], by simp [chunk], rfl, rfl⟩,
    Int.le_refl _, Int.le_refl _, Nat.le_refl _, rfl, [frame b false], [slots b], ?_,
    .cons page .nil, by simp [chunk], rfl⟩
  cases b <;> exact framed stored _

private def changed (stored : Bool) : File limits .compatible where
  bytes := shortSource stored
  footer := ⟨68, 245⟩
  metadata := shortMetadata stored
  framed := (witness stored).1
  wire := (witness stored).2.1
  valid := (witness stored).2.2
  schema := schema
  leaves := V2SplitFixed.Fixture.writer.leaves
  groups := [batch false, batch true]
  ordered := .cons (ordered stored false) (.cons (ordered stored true) .nil)

public theorem original :
    (∃ f : File limits .compatible, f.bytes = source false ∧ f.metadata = metadata ∧ f.Geometry ∧ f.LocalLayout) ∧
    Layout.check limits schema (source false) = true ∧
    readAll limits schema (source false) = .ok ⟨schema, ⟨[batch false, batch true], .eos⟩⟩ := by
  let f := V2SplitFixed.Fixture.writer
  have geometry : f.Geometry := by
    rw [f.geometry_iff, f.check_footer]
    change Layout.footerOK schema 68 [rg false, rg true] = true
    decide +kernel
  obtain ⟨ok, layout, _, _, events, _⟩ := f.layout_eos geometry
  exact ⟨⟨f, rfl, rfl, geometry, layout⟩, ok, events⟩

public theorem wrong_total (stored : Bool) :
    (shortSource stored).toList = (source false).toList.set (if stored then 203 else 197) 62 ∧
    (∃ f : File limits .compatible, f.bytes = shortSource stored ∧ f.metadata = shortMetadata stored ∧ ¬ f.LocalLayout) ∧
    Layout.check limits schema (shortSource stored) = false ∧
    readAll limits schema (shortSource stored) = readAll limits schema (source false) := by
  let f := changed stored
  have no : Layout.check limits f.schema f.bytes = false := by
    rw [f.check_footer]
    change Layout.footerOK schema 68 [rg false, reportedGroup stored true] = false
    cases stored <;> decide +kernel
  exact ⟨Bytes.toList_ofList _, ⟨f, rfl, rfl, by rw [← f.layout_iff, no]; decide⟩,
    no, f.readAll_eos.1.trans original.2.2.symm⟩

public theorem bad_lanes :
    Layout.check limits schema (source true) = true ∧
    readAll limits schema (source true) = .ok ⟨schema, ⟨[batch false],
      .readError (.decode 1 (.column (.page 1 0 "f" 0 36 (.decode (.split (.scalar .truncated))))))⟩⟩ := by
  refine ⟨?_, Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Examples.later_error⟩
  obtain ⟨s, checked, _, extent, md, bs, binds, _⟩ :=
    openLeaves (V2SplitFixed.Fixture.input true) schema (V2SplitFixed.Fixture.leaves true)
  change Snapshot.check (Failure := Error) limits.snapshot (source true) = .ok s at checked
  simp only [Layout.check, checked, binds, extent, md]
  exact V2SplitFixed.Fixture.writer.check_footer.symm.trans original.2.1

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Layout.Fixture
