module

public import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Frame.Defs
public import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Thms
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import Silmaril.Formats.Compression.Lossless.Thms
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Thms
import Silmaril.Formats.Parquet.PageBody.Collection.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Frame

open Silmaril.Formats
open Silmaril.Formats.Parquet
open FlatColumn.Expanded
open Silmaril.Formats.Parquet.Int32ByteArrayGroup
open Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain

/-- The same prefix and identity-coded suffix account for both byte sizes. -/
private theorem sizes_eq {sizes : ScalarPage.Sizes} {n r rb db : Nat} {flag : Option Bool}
    {stored levels values : List UInt8}
    (h : PageBody.HoldsWith PageBody.table 0 sizes (.v2 n r rb db flag) stored (.v2 levels values)) :
    sizes.compressed = sizes.uncompressed ∧ db ≤ sizes.compressed := by
  obtain ⟨_, _, _, _, _, ver, prefixC, prefixU, _, encoded, _, slice⟩ := h
  cases ver
  rw [PageBody.v2Codec_zero] at slice
  obtain ⟨c, u, identity⟩ := slice
  have same : values = encoded := Compression.Lossless.decodes_iff_interpret.mp identity
  rw [same] at u
  omega

private theorem null_count (slots : List (Option Int32)) : slots.countP Option.isNone = slots.count none := by
  rw [List.count_eq_countP]
  exact List.countP_congr (by simp)

variable {layout : FlatColumn.Layout} {source : Bytes} {frame : Page.Frame} {slots : List (Option Int32)}

theorem facts (witness : FrameSlots layout 0 source frame slots) :
    ∃ info, FrameFacts layout frame.value slots info := by
  cases layout <;> obtain ⟨m, hm, levels, values, stored, meaning⟩ := witness
  all_goals
    cases kind : frame.value.kind <;> simp [pageMeta, OptionalChunk.pageMeta, kind] at hm
    obtain ⟨plain, rfl⟩ := hm
    obtain ⟨sizes, defs⟩ := sizes_eq stored
  · obtain ⟨⟨rep, empty, nulls, rows⟩, _, ints, len, _, rfl⟩ := meaning
    refine ⟨_, kind, plain, sizes, rep, defs, rows, by simpa using len, ?_, fun _ => ⟨empty, nulls, ?_⟩⟩
    · dsimp only at nulls
      simp [nulls]
    · simp
  · obtain ⟨len, nulls, _⟩ := optional_counts meaning
    exact ⟨_, kind, plain, sizes, meaning.1.1, defs, meaning.1.2.1, len, (null_count slots).trans nulls, by simp⟩

theorem admitPage_iff_no_crc {limits : FlatColumn.Limits} {ε : Type}
    (witness : FrameSlots layout 0 source frame slots)
    (fits : PageFits limits frame.value) :
    FlatColumn.admitPage (ε := ε) .uncompressed limits Plain.ByteArray.File.policy layout frame.value = .ok () ↔
      frame.value.crc = none := by
  constructor
  · cases crc : frame.value.crc with
    | none => simp
    | some _ => simp [FlatColumn.admitPage, crc, bind, Except.bind]
  intro crc
  obtain ⟨info, h⟩ := facts witness
  obtain ⟨_, _, _, cap, run, count⟩ := fits
  simp only [FlatColumn.pageSlots, h.kind] at run count
  have defs : info.definitionBytes ≤ frame.value.uncompressedSize := h.sizes ▸ h.definitions
  have nulls : info.numNulls ≤ info.numValues := by rw [← h.nulls, ← h.length]; exact List.countP_le_length
  have required := h.required
  simp [FlatColumn.admitPage, FlatColumn.pageParameters, Plain.ByteArray.File.policy, h.kind, crc,
    h.sizes, Nat.not_lt.mpr cap, h.plain, Nat.not_lt.mpr count, Nat.not_le.mpr run, h.repetitions,
    Nat.not_lt.mpr defs, h.rows, Nat.not_lt.mpr nulls]
  cases layout <;> simp_all [pure, Except.pure]

theorem runPage_ok {limits : Limits} {leaf : Footer.SchemaElement} {metadata : Footer.ColumnMetadata}
    (codec : metadata.codec = 0) (witness : FrameSlots layout metadata.codec source frame slots)
    (fits : PageFits limits.column frame.value) (rep : leaf.repetition = some layout.repetition) :
    FlatColumn.runPage .uncompressed limits.column (decodeInt32 limits layout) leaf metadata source frame =
      .ok slots := by
  have decoded := decodeInt32_complete (leaf := leaf) codec witness fits
  obtain ⟨info, h⟩ := facts (codec ▸ witness)
  have nulls : FlatColumn.wrongNullCount leaf frame.value slots = false := by
    simp only [FlatColumn.wrongNullCount, h.kind, h.nulls, rep]
    cases layout with
    | required => simp [(h.required rfl).2.2]
    | optional => simp [FlatColumn.Layout.repetition]
  simp [FlatColumn.runPage, FlatColumn.pageChecksum, decoded, FlatColumn.pageSlots, h.kind, h.length,
    nulls, Except.mapError, bind, Except.bind]

end Silmaril.Proofs.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Frame
