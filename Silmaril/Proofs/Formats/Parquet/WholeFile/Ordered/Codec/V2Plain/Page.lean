module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Defs
import Silmaril.Formats.Parquet.PageBody.Thms
import Silmaril.Formats.Parquet.ScalarPage.Thms
import Silmaril.Formats.Parquet.FlatPage.Thms
import Silmaril.Formats.Parquet.Plain.ByteArray.Thms
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Thms
import Silmaril.Formats.Parquet.Page.Checksum.Thms
import all Silmaril.Formats.Parquet.FlatScan.Scalar.Defs
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import all Silmaril.Formats.Parquet.FlatScan.Snappy.Defs
import all Silmaril.Formats.Parquet.Int32ByteArrayGroup.Defs
import all Silmaril.Formats.Parquet.Plain.ByteArray.File.Defs

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Formats.Parquet.WholeFile
open Silmaril.Formats.Parquet.WholeFile.Ordered.Codec
open Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain
open Int32ByteArrayGroup (Limits decodeByteArray)
open Int32ByteArrayGroup.V2Plain (PageFits)
open Plain.ByteArray.File (policy)
open FlatColumn (admitPage runPage pageSlots frameBody pageParameters)

private theorem slice {b : Payload.Bounds} {id : Int} {input out : List UInt8} (supported : id = 0 ∨ id = 1)
    (h : PageBody.CodecSlice id b.compressedSize b.expectedSize input out)
    (stored : b.compressedSize ≤ b.compressedLimit) (expanded : b.expectedSize ≤ b.outputLimit) :
    Payload.decode b id input = .ok out ∧ (id = 0 → input.length = out.length) := by
  obtain ⟨size, len, codec, pin, meaning⟩ := h
  rcases supported with rfl | rfl <;> cases Option.some.inj pin
  · exact ⟨(PageBody.decode_specified_iff (codec := .uncompressed) trivial).mpr
      ⟨meaning, size, stored, len, expanded⟩, fun _ => congrArg List.length meaning.symm⟩
  · exact ⟨PageBody.decode_snappy_iff.mpr ⟨meaning, size, stored, len, expanded⟩, by simp⟩

variable {limits : Limits} {source : Bytes} {f : Page.Frame} {codec : ChunkCodec}
  {k : Kind} {xs : List (Option (Value k))} {leaf : Footer.SchemaElement} {metadata : Footer.ColumnMetadata}

private theorem checked (crc : Checksum codec source f) (within : Page.Checksum.PayloadWithin source f)
    (fits : PageFits limits.column f.value) :
    (codec = .uncompressed → f.value.crc = none) ∧
      ∃ status, FlatColumn.pageChecksum codec.profile limits.column source f = .ok status := by
  cases declared : f.value.crc with
  | none =>
    refine ⟨fun _ => rfl, .absent, ?_⟩
    cases codec
    · rfl
    · exact Page.Checksum.verify_absent_iff.mpr ⟨fits.2.2.1, within, declared⟩
  | some n =>
    obtain ⟨rfl, correct⟩ := crc n declared
    exact ⟨by simp, .valid n, Page.Checksum.verify_valid_iff.mpr ⟨fits.2.2.1, within, declared, correct⟩⟩

private theorem count {α : Type} (xs : List (Option α)) :
    (xs.map Option.isSome).count true + xs.countP Option.isNone = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp_all <;> omega

public theorem required_mask {α : Type} {xs : List (Option α)} {ds : Bytes} {n : Nat}
    (wire : FlatPage.MaskWire .required n ds (xs.map Option.isSome)) :
    ds.length = 0 ∧ xs.countP Option.isNone = 0 ∧ xs.all Option.isSome := by
  obtain ⟨rfl, all⟩ := wire
  have eq := count xs
  have len := congrArg List.length all
  simp [all] at eq
  simp only [List.length_map, List.length_replicate] at len
  refine ⟨rfl, by omega, List.all_eq_true.mpr ?_⟩
  intro v mem
  have yes := List.mem_map_of_mem (f := Option.isSome) mem
  rw [all] at yes
  exact (List.mem_replicate.mp yes).2

private theorem prepared {ε : Type} (w : Slots codec source f k xs) (fits : PageFits limits.column f.value)
    (rep : leaf.repetition = some k.layout.repetition) (crc : codec = .uncompressed → f.value.crc = none) :
    admitPage (ε := ε) codec.profile limits.column policy k.layout f.value = .ok () ∧
      xs.length = pageSlots f.value ∧ FlatColumn.wrongNullCount leaf f.value xs = false ∧
      ∃ p raw, pageParameters k.layout codec.profile.id f.value = some p ∧
        ScalarPage.prepare p limits.byteArray.scalar (frameBody source f) = .ok ⟨xs.map Option.isSome, .ofList raw⟩ ∧
        Values k raw xs ∧ raw.length ≤ limits.column.maxPageBytes := by
  obtain ⟨i, flat, ds, raw, kind, plain, reps, rows, nulls, schema, mask, body, vals⟩ := w
  obtain ⟨_, _, _, _, _, ver, prefixC, prefixU, size, encoded, split, expansion⟩ := body
  cases ver
  simp only [reps, Nat.zero_add, Bytes.length_toList] at size prefixC prefixU expansion
  let p : ScalarPage.Parameters :=
    ⟨⟨f.value.compressedSize, f.value.uncompressedSize⟩, k.layout.levels, i.numValues, codec.profile.id, i.encoding,
      .v2 i.numNulls i.numRows i.repetitionBytes i.definitionBytes (some i.isCompressed)⟩
  let l := limits.byteArray.scalar
  obtain ⟨smallC, smallU, capC, capU, run, cap⟩ := fits
  simp only [pageSlots, kind] at run cap
  have stored := expansion.1
  have expanded := expansion.2.1
  have extent : (frameBody source f).length = f.value.compressedSize := by
    rw [← Bytes.length_toList, split, List.length_append, Bytes.length_toList, size, stored]
    omega
  have valid : ScalarPage.validateFor 0 p l (frameBody source f) = .ok flat := by
    simp [ScalarPage.validateFor, p, l, Int32ByteArrayGroup.Limits.byteArray, Plain.ByteArray.File.Limits.scalar,
      plain, extent, schema, Nat.not_le.mpr smallC, Nat.not_le.mpr smallU,
      Nat.not_lt.mpr capC, Nat.not_lt.mpr capU, Nat.not_le.mpr run, Nat.not_lt.mpr cap]
  have defCap : i.definitionBytes ≤ l.levels.bytes := by change _ ≤ limits.column.maxPageBytes; omega
  have parts : ScalarPage.splitV2 p.sizes l.levels.bytes i.repetitionBytes i.definitionBytes
      (frameBody source f) = .ok (ds, encoded) :=
    ScalarPage.splitV2_ok_iff.mpr ⟨reps, prefixC, prefixU, extent, defCap, size, split⟩
  have validity : FlatPage.readMask flat i.numValues l.levels ds = .ok (xs.map Option.isSome) :=
    FlatPage.readMask_ok_iff.mpr ⟨run, cap, size ▸ defCap, mask⟩
  let id := ScalarPage.v2Codec codec.profile.id (some i.isCompressed)
  obtain ⟨suffix, identity⟩ := slice (b := l.payloadBounds p.sizes i.definitionBytes)
    (id := id) (by cases codec <;> cases h : i.isCompressed <;> simp [id, ScalarPage.v2Codec, h,
      ChunkCodec.profile, FlatColumn.CodecProfile.id, Payload.Codec.id])
    expansion ((Nat.sub_le _ _).trans capC) ((Nat.sub_le _ _).trans capU)
  have same (h : codec = .uncompressed) : f.value.compressedSize = f.value.uncompressedSize := by
    have eq := identity (by unfold id; rw [h]; cases i.isCompressed <;> rfl)
    omega
  have len : xs.length = i.numValues := by simpa using FlatPage.readMask_length validity
  have counts := count xs
  have nullCap : i.numNulls ≤ i.numValues := by omega
  have present : (xs.map Option.isSome).count true = i.numValues - i.numNulls := by omega
  have req (h : k.layout = .required) : i.definitionBytes = 0 ∧ i.numNulls = 0 ∧ xs.all Option.isSome := by
    rw [h] at schema
    cases Option.some.inj schema
    simpa [size, nulls] using required_mask mask
  refine ⟨?_, by simpa [pageSlots, kind], ?_, p, raw, by simp [pageParameters, kind, p], ?_, vals, by omega⟩
  · have absent : (codec.profile != .snappy && f.value.crc.isSome) = false := by
      cases codec <;> simp [ChunkCodec.profile, crc]
    have equal : (codec.profile == .uncompressed && f.value.compressedSize != f.value.uncompressedSize) = false := by
      cases codec <;> simp [ChunkCodec.profile, same]
    simp [admitPage, pageParameters, policy, absent, equal, Nat.not_lt.mpr capC, Nat.not_lt.mpr capU,
      kind, plain, Nat.not_lt.mpr cap, Nat.not_le.mpr run, reps, Nat.not_lt.mpr prefixC,
      Nat.not_lt.mpr prefixU, rows, Nat.not_lt.mpr nullCap]
    cases h : k.layout <;> simp_all [pure, Except.pure]
  · simp only [FlatColumn.wrongNullCount, kind, nulls, rep]
    cases h : k.layout
    · simp [(req h).2.2]
    · simp [FlatColumn.Layout.repetition]
  · change ScalarPage.prepare p l _ = _
    simp only [ScalarPage.prepare, ScalarPage.prepareFor, valid, bind, Except.bind]
    change ScalarPage.prepareV2 p l flat _ _ _ _ _ _ = _
    unfold id at suffix
    simp only [ScalarPage.prepareV2, show p.numValues = i.numValues from rfl, show p.codec = codec.profile.id from rfl,
      Nat.not_lt.mpr nullCap, rows, parts, validity, present, suffix, ne_eq, not_true_eq_false, ↓reduceIte,
      Except.mapError, bind, Except.bind, pure, Except.pure]

variable {layout : FlatColumn.Layout}

private theorem adapter {header : Page.Header} {body : Bytes} {p : ScalarPage.Parameters}
    (params : pageParameters layout codec.profile.id header = some p) :
    decodeInt32 limits layout codec leaf metadata header body =
      (ScalarPage.decode .int32 p limits.byteArray.scalar body).mapError FlatScan.AdapterError.scalar := by
  obtain ⟨_, _, _, t⟩ := header
  cases t <;> simp [pageParameters] at params
  all_goals subst p; cases codec <;> cases layout <;> rfl

public theorem run_int32 {xs : List (Option Int32)}
    (w : Slots codec source f (.int32 layout) xs) (fits : PageFits limits.column f.value)
    (crc : Checksum codec source f) (within : Page.Checksum.PayloadWithin source f)
    (rep : leaf.repetition = some layout.repetition) :
    admitPage (ε := FlatScan.AdapterError) codec.profile limits.column policy layout f.value = .ok () ∧
      xs.length = pageSlots f.value ∧
      runPage codec.profile limits.column (decodeInt32 limits layout codec) leaf metadata source f = .ok xs := by
  obtain ⟨absent, _, check⟩ := checked crc within fits
  obtain ⟨ok, len, nulls, p, raw, params, prep, vals, _⟩ := prepared (ε := FlatScan.AdapterError) w fits rep absent
  have align := FlatPage.reconstruct_ok_iff (slots := xs) |>.mpr ⟨rfl, rfl⟩
  have arity := (FlatPage.reconstruct_exists_iff _ _).mp ⟨xs, align⟩
  have words := (FlatColumn.Expanded.plainInt32_iff_decode raw (xs.filterMap id)).mp vals
  change pageParameters layout _ _ = _ at params
  change FlatColumn.wrongNullCount _ _ xs = _ at nulls
  change xs.length = _ at len
  change ScalarPage.prepare p _ _ = .ok ⟨xs.map Option.isSome, .ofList raw⟩ at prep
  refine ⟨ok, len, ?_⟩
  simp only [runPage, check, adapter params, ScalarPage.decode, prep, ScalarPage.Kind.readPlain, arity,
    words, align, Except.mapError, bind, Except.bind, len, nulls, Bool.false_eq_true, ne_eq,
    not_true_eq_false, ↓reduceIte]

public theorem run_byteArray {xs : List (Option Bytes)}
    (w : Slots codec source f (.byteArray layout) xs) (fits : PageFits limits.column f.value)
    (crc : Checksum codec source f) (within : Page.Checksum.PayloadWithin source f)
    (rep : leaf.repetition = some layout.repetition) (pin : metadata.codec = codec.profile.id)
    (cap : ∀ x ∈ xs.filterMap id, x.length ≤ limits.maxValueBytes) :
    admitPage (ε := Plain.ByteArray.File.PageError) codec.profile limits.column policy layout f.value = .ok () ∧
      xs.length = pageSlots f.value ∧
      runPage codec.profile limits.column (decodeByteArray limits layout) leaf metadata source f = .ok xs := by
  obtain ⟨absent, _, check⟩ := checked crc within fits
  obtain ⟨ok, len, nulls, p, raw, params, prep, vals, total⟩ :=
    prepared (ε := Plain.ByteArray.File.PageError) w fits rep absent
  have align := FlatPage.reconstruct_ok_iff (slots := xs) |>.mpr ⟨rfl, rfl⟩
  have arity := (FlatPage.reconstruct_exists_iff _ _).mp ⟨xs, align⟩
  have read : Plain.ByteArray.decode limits.byteArray.values ((xs.map Option.isSome).count true)
      (.ofList raw) = .ok (xs.filterMap id) := by
    apply Plain.ByteArray.decode_ok_iff.mpr
    rw [Bytes.length_ofList, Bytes.toList_ofList]
    exact ⟨total, vals.1, arity.symm, fun v hv => ⟨vals.2 v hv, cap v hv⟩⟩
  change pageParameters layout _ _ = _ at params
  change FlatColumn.wrongNullCount _ _ xs = _ at nulls
  change xs.length = _ at len
  change ScalarPage.prepare p _ _ = .ok ⟨xs.map Option.isSome, .ofList raw⟩ at prep
  refine ⟨ok, len, ?_⟩
  simp only [runPage, check, decodeByteArray, Plain.ByteArray.File.decodePage, pin, params, ScalarPage.decode,
    prep, ScalarPage.Kind.readPlain, read, align, Except.mapError, bind, Except.bind, len, nulls,
    Bool.false_eq_true, ne_eq, not_true_eq_false, ↓reduceIte]

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain
