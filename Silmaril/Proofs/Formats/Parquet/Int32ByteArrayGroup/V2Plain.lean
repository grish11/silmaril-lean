module

public import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Defs
public import Silmaril.Formats.Parquet.Int32ByteArrayGroup.Defs
import all Silmaril.Formats.Parquet.Int32ByteArrayGroup.Defs
import all Silmaril.Formats.Parquet.FlatScan.Scalar.Defs
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import Silmaril.Formats.Compression.Lossless.Thms
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Thms
import Silmaril.Formats.Parquet.FlatPage.Thms
import Silmaril.Formats.Parquet.PageBody.Collection.Thms
import Silmaril.Formats.Parquet.PageBody.Thms
import Silmaril.Formats.Parquet.ScalarPage.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.Int32ByteArrayGroup.V2Plain

open Silmaril.Formats
open Silmaril.Formats.Parquet
open FlatColumn.Expanded
open Silmaril.Formats.Parquet.Int32ByteArrayGroup
open Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain

private theorem assemble_projections {ds ints slots} (h : Assemble ds ints slots) :
    slots.map Option.isSome = ds.map (· == 1) ∧ slots.filterMap id = ints := by
  induction h <;> simp_all

private theorem plain_unique {bytes : List UInt8} {xs ys : List Int32}
    (h : PlainInt32 bytes xs) (k : PlainInt32 bytes ys) : xs = ys := by
  have size := (plainInt32_length h).symm.trans (plainInt32_length k)
  have len : xs.length = ys.length := by omega
  rw [plainInt32_iff_decode, len] at h
  exact Except.ok.inj (h.symm.trans ((plainInt32_iff_decode _ _).mp k))

/-- The header fixes the split point. For codec 0 both flags leave the suffix unchanged. -/
private theorem sections_eq {sizes : ScalarPage.Sizes} {version : ScalarPage.Version}
    {stored levels values levels' values' : List UInt8}
    (h : PageBody.HoldsWith PageBody.table 0 sizes version stored (.v2 levels values))
    (k : PageBody.HoldsWith PageBody.table 0 sizes version stored (.v2 levels' values')) :
    levels = levels' ∧ values = values' := by
  obtain ⟨_, _, _, _, _, rfl, _, _, len, _, split, slice⟩ := h
  obtain ⟨_, _, _, _, _, ver, _, _, len', _, split', slice'⟩ := k
  cases ver
  obtain ⟨eq, rfl⟩ := List.append_inj (split.symm.trans split') (len.trans len'.symm)
  rw [PageBody.v2Codec_zero] at slice slice'
  exact ⟨eq, (Compression.Lossless.decodes_iff_interpret.mp slice.2.2).trans
    (Compression.Lossless.decodes_iff_interpret.mp slice'.2.2).symm⟩

private theorem validated_layout {params : ScalarPage.Parameters} {limits : ScalarPage.Limits}
    {body : Bytes} {layout : FlatPage.Layout} (h : ScalarPage.validate params limits body = .ok layout) :
    params.schema.layout? = some layout := by
  unfold ScalarPage.validate ScalarPage.validateFor at h
  dsimp only at h
  split_ifs at h
  cases e : params.schema.layout? <;> simp [e] at h
  simp [h]

/-- Reuse the successful preparation's budgets for the independent mask.
The common scalar byte length also fixes the number of PLAIN words. -/
private theorem scalar_projections {params : ScalarPage.Parameters} {limits : ScalarPage.Limits}
    {n r rb db : Nat} {flag : Option Bool} {layout : FlatPage.Layout} {body : Bytes}
    {levels values : List UInt8} {observed expected : List (Option Int32)}
    (codec : params.codec = 0) (version : params.version = .v2 n r rb db flag)
    (schema : params.schema.layout? = some layout)
    (stored : PageBody.HoldsWith PageBody.table 0 params.sizes params.version body.toList (.v2 levels values))
    (mask : FlatPage.MaskWire layout params.numValues (.ofList levels) (expected.map Option.isSome))
    (plain : PlainInt32 values (expected.filterMap id))
    (read : ScalarPage.decode .int32 params limits body = .ok observed) :
    observed.map Option.isSome = expected.map Option.isSome ∧ observed.filterMap id = expected.filterMap id := by
  obtain ⟨page, ints, prep, decoded, validity, present, len, _⟩ := ScalarPage.decode_sound read
  obtain ⟨actual, valid, wire⟩ := ScalarPage.prepare_sound prep
  cases Option.some.inj ((validated_layout valid).symm.trans schema)
  have specified : ∀ c, Payload.Codec.ofId params.codec = some c → PageBody.Specified c := by
    rw [codec]
    intro c h
    cases h
    trivial
  obtain ⟨defs, holds, readMask⟩ := PageBody.prepared_v2_holds version wire specified
  rw [codec, ← PageBody.holdsWith_table_iff] at holds
  obtain ⟨rfl, rfl⟩ := sections_eq stored holds
  rw [Bytes.ofList_toList] at mask
  obtain ⟨bound, count, size, _⟩ := FlatPage.readMask_ok_iff.mp readMask
  have same := FlatPage.readMask_ok_iff.mpr ⟨bound, count, size, mask⟩
  refine ⟨validity.trans (Except.ok.inj (readMask.symm.trans same)), present.trans (plain_unique ?_ plain)⟩
  rw [plainInt32_iff_decode, len, Bytes.ofList_toList]
  exact decoded

private theorem of_mapError {α ε δ : Type} {f : ε → δ} {e : Except ε α} {v : α}
    (h : e.mapError f = .ok v) : e = .ok v := by
  cases e <;> simp_all [Except.mapError]

private theorem callback_v2 {limits : Limits} {layout : FlatColumn.Layout}
    {leaf : Footer.SchemaElement} {metadata : Footer.ColumnMetadata} {header : Page.Header}
    {body : Bytes} {info : Page.DataV2} {observed : List (Option Int32)}
    (kind : header.kind = .dataV2 info) (read : decodeInt32 limits layout leaf metadata header body = .ok observed) :
    ScalarPage.decode .int32
      ⟨⟨header.compressedSize, header.uncompressedSize⟩, layout.levels, info.numValues, 0, info.encoding,
        .v2 info.numNulls info.numRows info.repetitionBytes info.definitionBytes (some info.isCompressed)⟩
      limits.byteArray.scalar body = .ok observed := by
  cases header
  cases kind
  apply of_mapError (f := FlatScan.AdapterError.scalar)
  cases layout <;> exact read

theorem projections {limits : Limits} {layout : FlatColumn.Layout} {leaf : Footer.SchemaElement}
    {metadata : Footer.ColumnMetadata} {source : Bytes} {frame : Page.Frame} {observed expected : List (Option Int32)}
    (codec : metadata.codec = 0) (witness : FrameSlots layout metadata.codec source frame expected)
    (read : decodeInt32 limits layout leaf metadata frame.value (FlatColumn.frameBody source frame) = .ok observed) :
    observed.map Option.isSome = expected.map Option.isSome ∧ observed.filterMap id = expected.filterMap id := by
  rw [codec] at witness
  cases layout <;> obtain ⟨m, hm, levels, values, stored, meaning⟩ := witness
  all_goals
    cases kind : frame.value.kind <;> simp [pageMeta, OptionalChunk.pageMeta, kind] at hm
    obtain ⟨_, rfl⟩ := hm
    have decoded := callback_v2 kind read
  · obtain ⟨_, rfl, ints, len, plain, rfl⟩ := meaning
    refine scalar_projections (layout := .required) rfl rfl rfl stored ?_ ?_ decoded
    · exact ⟨rfl, by simp [Function.comp_def, List.map_const', len]⟩
    · simpa using plain
  · obtain ⟨_, _, ds, ints, wire, _, _, plain, assembled⟩ := meaning
    obtain ⟨mask, present⟩ := assemble_projections assembled
    refine scalar_projections (layout := .optional) rfl rfl rfl stored ?_ ?_ decoded
    · exact ⟨ds, by simpa using wire, mask⟩
    · rwa [present]

end Silmaril.Proofs.Formats.Parquet.Int32ByteArrayGroup.V2Plain
