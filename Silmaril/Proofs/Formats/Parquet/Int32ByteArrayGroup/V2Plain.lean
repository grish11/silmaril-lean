module

public import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Defs
public import Silmaril.Formats.Parquet.Int32ByteArrayGroup.Defs
import all Silmaril.Formats.Parquet.Int32ByteArrayGroup.Defs
import all Silmaril.Formats.Parquet.FlatScan.Scalar.Defs
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Thms
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Thms
import Silmaril.Formats.Parquet.FlatPage.Thms
import Silmaril.Formats.Parquet.PageBody.Collection.Complete.Thms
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

private def params (layout : FlatColumn.Layout) (header : Page.Header) (info : Page.DataV2) :
    ScalarPage.Parameters :=
  ⟨⟨header.compressedSize, header.uncompressedSize⟩, layout.levels, info.numValues, 0, info.encoding,
    .v2 info.numNulls info.numRows info.repetitionBytes info.definitionBytes (some info.isCompressed)⟩

private theorem callback_v2 {limits : Limits} {layout : FlatColumn.Layout}
    {leaf : Footer.SchemaElement} {metadata : Footer.ColumnMetadata} {header : Page.Header}
    {body : Bytes} {info : Page.DataV2} (kind : header.kind = .dataV2 info) :
    decodeInt32 limits layout leaf metadata header body =
      (ScalarPage.decode .int32 (params layout header info) limits.byteArray.scalar body).mapError
        FlatScan.AdapterError.scalar := by
  cases header
  cases kind
  cases layout <;> rfl

private theorem slot_counts (slots : List (Option Int32)) :
    (slots.map Option.isSome).count true + slots.count none = slots.length := by
  induction slots with
  | nil => rfl
  | cons x xs ih => cases x <;> simp_all <;> omega

/-- The witnessed prefix and suffix supply the exact body extent. The
same byte budget used for the whole page also admits both sections. -/
private theorem scalar_complete {limits : Limits} {layout : FlatColumn.Layout} {flat : FlatPage.Layout}
    {header : Page.Header} {info : Page.DataV2} {body : Bytes} {levels values : List UInt8}
    {slots : List (Option Int32)}
    (kind : header.kind = .dataV2 info) (encoding : info.encoding = 0) (fits : PageFits limits.column header)
    (schema : layout.levels.layout? = some flat) (rep : info.repetitionBytes = 0) (rows : info.numRows = info.numValues)
    (len : slots.length = info.numValues) (nulls : slots.count none = info.numNulls)
    (stored : PageBody.HoldsWith PageBody.table 0 (params layout header info).sizes
      (params layout header info).version body.toList (.v2 levels values))
    (mask : FlatPage.MaskWire flat info.numValues (.ofList levels) (slots.map Option.isSome))
    (plain : PlainInt32 values (slots.filterMap id)) :
    ScalarPage.decode .int32 (params layout header info) limits.byteArray.scalar body = .ok slots := by
  obtain ⟨smallC, smallU, capC, capU, run, cap⟩ := fits
  simp only [FlatColumn.pageSlots, kind] at run cap
  obtain ⟨_, _, _, _, _, version, prefixC, prefixU, size, encoded, split, slice⟩ := stored
  cases version
  simp only [rep, Nat.zero_add, params] at prefixC prefixU size slice
  have extent : body.length = header.compressedSize := by
    rw [← Bytes.length_toList, split, List.length_append, size, slice.1]
    omega
  let p := params layout header info
  let l := limits.byteArray.scalar
  have valid : ScalarPage.validateFor 0 p l body = .ok flat := by
    simp [ScalarPage.validateFor, p, params, l, Limits.byteArray, Plain.ByteArray.File.Limits.scalar,
      encoding, extent, schema, Nat.not_le.mpr smallC, Nat.not_le.mpr smallU,
      Nat.not_lt.mpr capC, Nat.not_lt.mpr capU, Nat.not_le.mpr run, Nat.not_lt.mpr cap]
  have defCap : info.definitionBytes ≤ l.levels.bytes := Nat.le_trans prefixC capC
  have sections : ScalarPage.splitV2 p.sizes l.levels.bytes info.repetitionBytes info.definitionBytes body =
      .ok (.ofList levels, encoded) :=
    ScalarPage.splitV2_ok_iff.mpr ⟨rep, prefixC, prefixU, extent, defCap, by simpa, by simpa⟩
  have validity : FlatPage.readMask flat info.numValues l.levels (.ofList levels) = .ok (slots.map Option.isSome) :=
    FlatPage.readMask_ok_iff.mpr ⟨run, cap, by simpa [size] using defCap, mask⟩
  have suffix : Payload.decode (l.payloadBounds p.sizes info.definitionBytes)
      (ScalarPage.v2Codec 0 (some info.isCompressed)) encoded = .ok values := by
    apply PageBody.payload_completeOn _ _ _ _ _ slice
    exact ⟨.inl (PageBody.v2Codec_zero _), Nat.le_trans (Nat.sub_le _ _) capC, Nat.le_trans (Nat.sub_le _ _) capU⟩
  have counts := slot_counts slots
  have nullCap : info.numNulls ≤ info.numValues := by omega
  have present : (slots.map Option.isSome).count true = info.numValues - info.numNulls := by omega
  have prepared : ScalarPage.prepare p l body = .ok ⟨slots.map Option.isSome, .ofList values⟩ := by
    simp only [ScalarPage.prepare, ScalarPage.prepareFor, valid, bind, Except.bind]
    change ScalarPage.prepareV2 p l flat _ _ _ _ _ body = _
    simp only [ScalarPage.prepareV2, show p.numValues = info.numValues from rfl, show p.codec = 0 from rfl,
      Nat.not_lt.mpr nullCap, rows, sections, validity, present, suffix, ne_eq, not_true_eq_false, ↓reduceIte,
      Except.mapError, bind, Except.bind, pure, Except.pure]
  have reconstruct := FlatPage.reconstruct_ok_iff (slots := slots) |>.mpr ⟨rfl, rfl⟩
  have arity := (FlatPage.reconstruct_exists_iff _ _).mp ⟨slots, reconstruct⟩
  have words := (plainInt32_iff_decode _ _).mp plain
  change ScalarPage.decode .int32 p l body = _
  simp only [ScalarPage.decode, prepared, ScalarPage.Kind.readPlain, arity, words, reconstruct,
    Except.mapError, bind, Except.bind]

private theorem fits_of_decode {limits : Limits} {layout : FlatColumn.Layout} {header : Page.Header}
    {body : Bytes} {info : Page.DataV2} {observed : List (Option Int32)}
    (kind : header.kind = .dataV2 info)
    (read : ScalarPage.decode .int32 (params layout header info) limits.byteArray.scalar body = .ok observed) :
    PageFits limits.column header := by
  obtain ⟨_, _, prep, _⟩ := ScalarPage.decode_sound read
  obtain ⟨_, valid, _⟩ := ScalarPage.prepare_sound prep
  unfold ScalarPage.validate ScalarPage.validateFor at valid
  dsimp only at valid
  split_ifs at valid
  dsimp only [params, Limits.byteArray, Plain.ByteArray.File.Limits.scalar] at *
  simp only [PageFits, FlatColumn.pageSlots, kind]
  omega

private theorem callback_iff {limits : Limits} {layout : FlatColumn.Layout} {header : Page.Header}
    {leaf : Footer.SchemaElement} {metadata : Footer.ColumnMetadata} {body : Bytes} {info : Page.DataV2}
    {observed expected : List (Option Int32)} (kind : header.kind = .dataV2 info)
    (complete : PageFits limits.column header →
      ScalarPage.decode .int32 (params layout header info) limits.byteArray.scalar body = .ok expected) :
    decodeInt32 limits layout leaf metadata header body = .ok observed ↔
      PageFits limits.column header ∧ observed = expected := by
  rw [callback_v2 kind]
  constructor
  · intro read
    cases h : ScalarPage.decode .int32 (params layout header info) limits.byteArray.scalar body with
    | error _ => simp [h, Except.mapError] at read
    | ok slots =>
      have fits := fits_of_decode kind h
      rw [complete fits] at read
      exact ⟨fits, Except.ok.inj read.symm⟩
  · rintro ⟨fits, rfl⟩
    rw [complete fits]
    rfl

theorem decodeInt32_iff {limits : Limits} {layout : FlatColumn.Layout} {leaf : Footer.SchemaElement}
    {metadata : Footer.ColumnMetadata} {source : Bytes} {frame : Page.Frame} {observed expected : List (Option Int32)}
    (codec : metadata.codec = 0) (witness : FrameSlots layout metadata.codec source frame expected) :
    decodeInt32 limits layout leaf metadata frame.value (FlatColumn.frameBody source frame) = .ok observed ↔
      PageFits limits.column frame.value ∧ observed = expected := by
  rw [codec] at witness
  cases layout <;> obtain ⟨m, hm, levels, values, stored, meaning⟩ := witness
  all_goals
    cases kind : frame.value.kind <;> simp [pageMeta, OptionalChunk.pageMeta, kind] at hm
    obtain ⟨encoding, rfl⟩ := hm
    apply callback_iff kind
    intro fits
  · obtain ⟨⟨rep, _, nulls, rows⟩, rfl, ints, len, plain, rfl⟩ := meaning
    refine scalar_complete (flat := .required) kind encoding fits rfl rep rows (by simpa using len)
      ?_ stored ?_ ?_
    · dsimp only at nulls
      rw [nulls]
      exact List.count_eq_zero.mpr (by simp)
    · exact ⟨rfl, by simp [Function.comp_def, List.map_const', len]⟩
    · simpa using plain
  · obtain ⟨len, nulls, _⟩ := optional_counts meaning
    obtain ⟨⟨rep, rows, _⟩, _, ds, ints, wire, _, _, plain, assembled⟩ := meaning
    obtain ⟨mask, present⟩ := assemble_projections assembled
    refine scalar_complete (flat := .optional) kind encoding fits rfl rep rows len nulls stored ?_ ?_
    · exact ⟨ds, by simpa using wire, mask⟩
    · rwa [present]

end Silmaril.Proofs.Formats.Parquet.Int32ByteArrayGroup.V2Plain
