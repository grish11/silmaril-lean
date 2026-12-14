module

public import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Frame.Thms
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Groups.Examples
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms
import all Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Groups.Examples
import all Silmaril.Formats.Parquet.Int32ByteArrayGroup.Defs
import all Silmaril.Formats.Parquet.FlatScan.Scalar.Defs
import all Silmaril.Formats.Parquet.Page.Header.Defs
import all Silmaril.Formats.ThriftCompact.Traversal.Defs

/-! The three codec-0 frames of the unchanged mixed two-group file. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32.GroupExamples

open Int32ByteArrayGroup (decodeInt32)
open Int32ByteArrayGroup.V2Plain
open RequiredChunk

/-- The ordered witness supplies the page semantics. Framing identifies
the sole frame with the one passed to the callback. -/
private theorem singleFrame {name : String} {layout : Layout} {b : Binding snapshot ⟨name, .int32, layout⟩}
    {g : Footer.RowGroup} {c : Footer.ColumnChunk} {s : Footer.Span} {codec : RequiredChunk.ChunkCodec}
    {slots : List (Option Int32)} {f : Page.Frame}
    (col : Column {} g c s codec slots layout b) (one : Page.readChunk {} snapshot.bytes s = .ok [f]) :
    FrameSlots layout c.metadata.codec snapshot.bytes f slots := by
  obtain ⟨_, _, _, pin, _⟩ := col.facts.2.1
  rw [pin]
  cases layout
  case' required => obtain ⟨_, rfl, _, ⟨_, _, frames, pages, flat, _⟩, _⟩ := col
  case' optional => obtain ⟨_, ⟨_, frames, _, _, _, _, pages, flat, _⟩, _⟩ := col
  all_goals
    cases Except.ok.inj ((Page.HeaderWire.readChunk_wire frames).symm.trans one)
    cases pages with
    | cons p rest =>
      cases rest
      rw [flat]
      simpa [FrameSlots] using p

private theorem frameAt (j : Fin snapshot.metadata.rowGroups.length) (i : Fin names.length)
    (c : Footer.ColumnChunk) (s : Footer.Span) (f : Page.Frame)
    (pos : snapshot.metadata.rowGroups[j.val].columns[i.val]? = some c)
    (span : Page.columnSpan snapshot.footer.start c.metadata = some s)
    (one : Page.readChunk {} snapshot.bytes s = .ok [f]) :
    FrameSlots (leaves.layout i) c.metadata.codec snapshot.bytes f ((expected[j.val]'j.isLt).map (· i)) := by
  obtain ⟨_, chunks⟩ := (selected.group j).2
  obtain ⟨_, _, cols⟩ := chunks.columns
  obtain ⟨_, atCol, col⟩ := cols i
  cases Option.some.inj (atCol.symm.trans pos)
  cases Option.some.inj (col.facts.1.symm.trans span)
  exact singleFrame col one

private theorem requiredFrame : FrameSlots .required 0 source MixedGzipExamples.second [some 2, some (-2)] :=
  frameAt ⟨1, by decide⟩ ⟨0, by decide⟩ rawX ⟨52, 84⟩ MixedGzipExamples.second
    rfl (by decide +kernel) (by decide +kernel)

private theorem firstOptionalFrame : FrameSlots .optional 0 source (Examples.optionalFrame 84) [some 5, none] :=
  frameAt ⟨0, by decide⟩ ⟨1, by decide⟩ (Examples.column "y" 84) ⟨84, 111⟩ (Examples.optionalFrame 84)
    rfl (by decide +kernel) (by decide +kernel)

private theorem secondOptionalFrame : FrameSlots .optional 0 source (Examples.optionalFrame 111) [none, some 5] :=
  frameAt ⟨1, by decide⟩ ⟨1, by decide⟩ (Examples.column "y" 111) ⟨111, 138⟩ (Examples.optionalFrame 111)
    rfl (by decide +kernel) (by decide +kernel)

theorem requiredCallback :
    decodeInt32 {} .required MixedGzipExamples.leaf rawX.metadata MixedGzipExamples.second.value
      (frameBody source MixedGzipExamples.second) = .ok [some 2, some (-2)] :=
  decodeInt32_complete rfl requiredFrame (by unfold PageFits; decide +kernel)

theorem firstOptionalCallback :
    decodeInt32 {} .optional (Examples.leaf "y") (Examples.column "y" 84).metadata
      (Examples.optionalFrame 84).value (frameBody source (Examples.optionalFrame 84)) = .ok [some 5, none] :=
  decodeInt32_complete rfl firstOptionalFrame (by unfold PageFits; decide +kernel)

theorem secondOptionalCallback :
    decodeInt32 {} .optional (Examples.leaf "y") (Examples.column "y" 111).metadata
      (Examples.optionalFrame 111).value (frameBody source (Examples.optionalFrame 111)) = .ok [none, some 5] :=
  decodeInt32_complete rfl secondOptionalFrame (by unfold PageFits; decide +kernel)

/-- The second optional page fits exactly six bytes and two slots.
A cap of one slot rejects the page even though only one value is present. -/
theorem optionalSlotLimit :
    let read (rows : Nat) := decodeInt32 { column := { maxPageBytes := 6, maxRows := rows } }
      .optional (Examples.leaf "y") (Examples.column "y" 111).metadata
      (Examples.optionalFrame 111).value (frameBody source (Examples.optionalFrame 111))
    read 2 = .ok [none, some 5] ∧ read 1 = .error (.scalar (.levels .countLimit)) := by
  exact ⟨decodeInt32_complete rfl secondOptionalFrame (by unfold PageFits; decide +kernel), by decide +kernel⟩

/-- The same framed witnesses pass both column checks without any success premise. -/
theorem requiredPage :
    admitPage (ε := FlatScan.AdapterError) .uncompressed {} Plain.ByteArray.File.policy .required
      MixedGzipExamples.second.value = .ok () ∧
    runPage .uncompressed {} (decodeInt32 {} .required) MixedGzipExamples.leaf rawX.metadata source
      MixedGzipExamples.second = .ok [some 2, some (-2)] := by
  have fits : PageFits {} MixedGzipExamples.second.value := by unfold PageFits; decide +kernel
  exact ⟨(admitPage_iff_no_crc requiredFrame fits).mpr rfl,
    runPage_ok (limits := {}) rfl requiredFrame fits rfl⟩

theorem secondOptionalPage :
    admitPage (ε := FlatScan.AdapterError) .uncompressed {} Plain.ByteArray.File.policy .optional
      (Examples.optionalFrame 111).value = .ok () ∧
    runPage .uncompressed {} (decodeInt32 {} .optional) (Examples.leaf "y") (Examples.column "y" 111).metadata
      source (Examples.optionalFrame 111) = .ok [none, some 5] := by
  have fits : PageFits {} (Examples.optionalFrame 111).value := by unfold PageFits; decide +kernel
  exact ⟨(admitPage_iff_no_crc secondOptionalFrame fits).mpr rfl,
    runPage_ok (limits := {}) rfl secondOptionalFrame fits rfl⟩

end Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32.GroupExamples
