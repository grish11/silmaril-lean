module

public import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Thms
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

private theorem callbackAt (limits : Int32ByteArrayGroup.Limits)
    (j : Fin snapshot.metadata.rowGroups.length) (i : Fin names.length)
    (c : Footer.ColumnChunk) (s : Footer.Span) (f : Page.Frame)
    (pos : snapshot.metadata.rowGroups[j.val].columns[i.val]? = some c) (codec : c.metadata.codec = 0)
    (span : Page.columnSpan snapshot.footer.start c.metadata = some s)
    (one : Page.readChunk {} snapshot.bytes s = .ok [f])
    (fits : PageFits limits.column f.value) :
    decodeInt32 limits (leaves.layout i) (leaves.binding i).leaf c.metadata f.value (frameBody snapshot.bytes f) =
      .ok ((expected[j.val]'j.isLt).map (· i)) := by
  obtain ⟨_, chunks⟩ := (selected.group j).2
  obtain ⟨_, _, cols⟩ := chunks.columns
  obtain ⟨_, atCol, col⟩ := cols i
  cases Option.some.inj (atCol.symm.trans pos)
  cases Option.some.inj (col.facts.1.symm.trans span)
  exact decodeInt32_complete codec (singleFrame col one) fits

theorem requiredCallback :
    decodeInt32 {} .required MixedGzipExamples.leaf rawX.metadata MixedGzipExamples.second.value
      (frameBody source MixedGzipExamples.second) = .ok [some 2, some (-2)] :=
  callbackAt {} ⟨1, by decide⟩ ⟨0, by decide⟩ rawX ⟨52, 84⟩ MixedGzipExamples.second rfl rfl
    (by decide +kernel) (by decide +kernel) (by unfold PageFits; decide +kernel)

theorem firstOptionalCallback :
    decodeInt32 {} .optional (Examples.leaf "y") (Examples.column "y" 84).metadata
      (Examples.optionalFrame 84).value (frameBody source (Examples.optionalFrame 84)) = .ok [some 5, none] :=
  callbackAt {} ⟨0, by decide⟩ ⟨1, by decide⟩ (Examples.column "y" 84) ⟨84, 111⟩ (Examples.optionalFrame 84)
    rfl rfl (by decide +kernel) (by decide +kernel) (by unfold PageFits; decide +kernel)

private theorem secondOptionalAt (limits : Int32ByteArrayGroup.Limits)
    (fits : PageFits limits.column (Examples.optionalFrame 111).value) :
    decodeInt32 limits .optional (Examples.leaf "y") (Examples.column "y" 111).metadata
      (Examples.optionalFrame 111).value (frameBody source (Examples.optionalFrame 111)) = .ok [none, some 5] :=
  callbackAt limits ⟨1, by decide⟩ ⟨1, by decide⟩ (Examples.column "y" 111) ⟨111, 138⟩ (Examples.optionalFrame 111)
    rfl rfl (by decide +kernel) (by decide +kernel) fits

theorem secondOptionalCallback :
    decodeInt32 {} .optional (Examples.leaf "y") (Examples.column "y" 111).metadata
      (Examples.optionalFrame 111).value (frameBody source (Examples.optionalFrame 111)) = .ok [none, some 5] :=
  secondOptionalAt {} (by unfold PageFits; decide +kernel)

/-- The second optional page fits exactly six bytes and two slots.
A cap of one slot rejects the page even though only one value is present. -/
theorem optionalSlotLimit :
    let read (rows : Nat) := decodeInt32 { column := { maxPageBytes := 6, maxRows := rows } }
      .optional (Examples.leaf "y") (Examples.column "y" 111).metadata
      (Examples.optionalFrame 111).value (frameBody source (Examples.optionalFrame 111))
    read 2 = .ok [none, some 5] ∧ read 1 = .error (.scalar (.levels .countLimit)) := by
  exact ⟨secondOptionalAt _ (by unfold PageFits; decide +kernel), by decide +kernel⟩

end Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32.GroupExamples
