module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Float.Layout.ExampleBytes
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Float.Layout.Thms
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Float.Layout.Footer
import all Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Float.Fixture
import all Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Float.File
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Float.Examples
import Silmaril.Formats.Parquet.Snapshot.Footer.Thms
import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Compatible.Thms
import all Silmaril.Formats.Parquet.FlatColumn.Defs

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Float.Layout.Fixture

open Silmaril.Formats Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Float
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Float.Examples
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Float.Layout.Examples
open Page.HeaderWire

private theorem framed (b : Bool) :
    ChunkFrames limits.column.framing shortSource ⟨offset b, offset b + 34⟩ [frame b false] := by
  refine ⟨Nat.le_add_right .., ?_, Nat.le_refl _, .cons ⟨?_, ?_, Nat.le_refl _⟩ (.nil _)⟩
  · rw [← fileFramed.stop]; cases b <;> decide
  · cases b <;> constructor <;> decide
  · simp only [sourceSlice, shortSource, source, Bytes.toList_ofList]
    cases b <;> exact V2Float.Fixture.compact false

private theorem same_body (b : Bool) :
    FlatColumn.frameBody shortSource (frame b false) = FlatColumn.frameBody (source false) (frame b false) := by
  apply Bytes.ext
  simp only [FlatColumn.frameBody, Footer.fileBytes, Bytes.toList, ByteArray.data_extract,
    Array.toList_extract, List.extract_eq_take_drop]
  change sourceSlice shortSource (offset b + 24) (offset b + 34) =
    sourceSlice (source false) (offset b + 24) (offset b + 34)
  simp only [sourceSlice, shortSource, source, Bytes.toList_ofList]
  cases b <;> rfl

private theorem ordered (b : Bool) :
    GroupWire limits shortSource schema {rg b with totalCompressedSize := some (if b then 33 else 34)}
      (batch b) := by
  have page : ByteStreamSplitPage.V2Float.FrameSlots (ByteStreamSplitPage.V2Float.pageLimits limits.column)
      .optional shortSource (frame b false) (slots b) := by
    have orig := V2Float.Fixture.page b false (by simp)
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
  cases b <;> exact framed _

private def changed : File limits .compatible where
  bytes := shortSource
  footer := ⟨72, 247⟩
  metadata := shortMetadata
  framed := fileFramed
  wire := by rw [show Footer.footerLength shortSource = 175 from fileFramed.width.symm]; exact fileWire
  valid := by
    have v := V2Float.Fixture.valid
    refine ⟨v.version, v.depthFits, v.schema, rfl, ?_⟩
    intro g hg
    simp only [shortMetadata, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact v.groups (rg false) (by simp [metadata])
    · exact v.groups (rg true) (by simp [metadata])
  schema := schema
  leaves := V2Float.Fixture.writer.leaves
  groups := [batch false, batch true]
  ordered := .cons (ordered false) (.cons (ordered true) .nil)

public theorem original :
    (∃ f : File limits .compatible, f.bytes = source false ∧ f.metadata = metadata ∧ f.Geometry ∧ f.LocalLayout) ∧
    Layout.check limits schema (source false) = true ∧
    readAll limits schema (source false) = .ok ⟨schema, ⟨[batch false, batch true], .eos⟩⟩ := by
  let f := V2Float.Fixture.writer
  have geometry : f.Geometry := by
    rw [f.geometry_iff, f.check_footer]
    change Layout.footerOK schema 72 [rg false, rg true] = true
    decide +kernel
  obtain ⟨ok, layout, _, _, events, _⟩ := f.layout_eos geometry
  exact ⟨⟨f, rfl, rfl, geometry, layout⟩, ok, events⟩

public theorem wrong_total :
    shortSource.toList = (source false).toList.set 205 66 ∧
    (∃ f : File limits .compatible, f.bytes = shortSource ∧ f.metadata = shortMetadata ∧ ¬ f.LocalLayout) ∧
    Layout.check limits schema shortSource = false ∧
    readAll limits schema shortSource = readAll limits schema (source false) := by
  have no : Layout.check limits changed.schema changed.bytes = false := by
    rw [changed.check_footer]
    change Layout.footerOK schema 72 [rg false, shortGroup] = false
    decide +kernel
  exact ⟨Bytes.toList_ofList _, ⟨changed, rfl, rfl, by rw [← changed.layout_iff, no]; decide⟩,
    no, changed.readAll_eos.1.trans original.2.2.symm⟩

public theorem bad_lanes :
    Layout.check limits schema (source true) = true ∧
    readAll limits schema (source true) = .ok ⟨schema, ⟨[batch false],
      .readError (.decode 1 (.column (.page 1 0 "f" 0 38 (.decode (.float (.scalar .truncated))))))⟩⟩ := by
  refine ⟨?_, Silmaril.Formats.Parquet.WholeFile.Ordered.V2Float.Examples.later_error⟩
  have framing := V2Float.Fixture.fileFramed true
  have wire := Footer.Wire.Compatible.readMetadataPrefix (V2Float.Fixture.fileWire true)
  rw [← show Footer.footerLength (source true) = 175 from framing.width.symm] at wire
  obtain ⟨s, checked, _, extent, md⟩ := Snapshot.check_flat_typed (limits := limits.snapshot)
    (Failure := Error) framing wire V2Float.Fixture.valid
  have binds : bindLeaves s schema = .ok (bindingAt V2Float.Fixture.writer md) :=
    bound V2Float.Fixture.writer md
  simp only [Layout.check, checked, binds, extent, md]
  exact V2Float.Fixture.writer.check_footer.symm.trans original.2.1

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Float.Layout.Fixture
