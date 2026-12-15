module

public import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.ByteArray.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.Defs
public import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Defs
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import all Silmaril.Formats.Parquet.Int32ByteArrayGroup.Defs
import all Silmaril.Formats.Parquet.Plain.ByteArray.File.Defs
import Silmaril.Formats.Parquet.Plain.ByteArray.Thms
import Silmaril.Formats.Parquet.FlatPage.Thms
import Silmaril.Formats.Parquet.Payload.Uncompressed.Thms
import Silmaril.Formats.Parquet.ScalarPage.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.Int32ByteArrayGroup.V2Plain.ByteArray

open Silmaril.Formats Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.Int32ByteArrayGroup
open Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain (PageFits)
open Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.ByteArray

variable {limits : Limits} {layout : FlatColumn.Layout} {source : Bytes} {frame : Page.Frame}
  {leaf : Footer.SchemaElement} {metadata : Footer.ColumnMetadata} {mask : List Bool}
  {scalars : List UInt8} {slots : List (Option Bytes)}

private theorem mask_count (xs : List Bool) : xs.count true + xs.count false = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp_all <;> omega

/-- After the exact definition prefix the scalar reader sees the entire
remaining body, including any trailing bytes. -/
private theorem prepared (sections : Sections layout source frame mask scalars)
    (fits : PageFits limits.column frame.value) :
    scalars.length ≤ limits.column.maxPageBytes ∧
    ∃ p, FlatColumn.pageParameters layout 0 frame.value = some p ∧
      ScalarPage.prepare p limits.byteArray.scalar (FlatColumn.frameBody source frame) =
        .ok ⟨mask, .ofList scalars⟩ := by
  obtain ⟨i, flat, defs, kind, plain, same, extent, rep, rows, len, nulls, size, split, schema, wire⟩ := sections
  obtain ⟨smallC, smallU, capC, capU, run, cap⟩ := fits
  simp only [FlatColumn.pageSlots, kind] at run cap
  let p : ScalarPage.Parameters :=
    ⟨⟨frame.value.compressedSize, frame.value.uncompressedSize⟩, layout.levels, i.numValues, 0, i.encoding,
      .v2 i.numNulls i.numRows i.repetitionBytes i.definitionBytes (some i.isCompressed)⟩
  let l := limits.byteArray.scalar
  have total : i.definitionBytes + scalars.length = frame.value.compressedSize := by
    rw [← size, ← Bytes.length_toList defs, ← List.length_append, ← split, Bytes.length_toList, extent]
  refine ⟨by omega, p, by simp [FlatColumn.pageParameters, kind, p], ?_⟩
  have valid : ScalarPage.validateFor 0 p l (FlatColumn.frameBody source frame) = .ok flat := by
    simp [ScalarPage.validateFor, p, l, Limits.byteArray, Plain.ByteArray.File.Limits.scalar,
      plain, extent, schema, Nat.not_le.mpr smallC, Nat.not_le.mpr smallU,
      Nat.not_lt.mpr capC, Nat.not_lt.mpr capU, Nat.not_le.mpr run, Nat.not_lt.mpr cap]
  have defCap : i.definitionBytes ≤ l.levels.bytes := by change _ ≤ limits.column.maxPageBytes; omega
  have parts : ScalarPage.splitV2 p.sizes l.levels.bytes i.repetitionBytes i.definitionBytes
      (FlatColumn.frameBody source frame) = .ok (defs, scalars) :=
    ScalarPage.splitV2_ok_iff.mpr ⟨rep, by dsimp [p]; omega, by dsimp [p]; omega, extent, defCap, size, split⟩
  have validity : FlatPage.readMask flat i.numValues l.levels defs = .ok mask :=
    FlatPage.readMask_ok_iff.mpr ⟨run, cap, size ▸ defCap, wire⟩
  have suffix : Payload.decode (l.payloadBounds p.sizes i.definitionBytes)
      (ScalarPage.v2Codec 0 (some i.isCompressed)) scalars = .ok scalars := by
    rw [show ScalarPage.v2Codec 0 (some i.isCompressed) = Payload.Codec.uncompressed.id by
      cases i.isCompressed <;> rfl]
    apply Payload.decode_uncompressed
    all_goals dsimp [ScalarPage.Limits.payloadBounds, p, l, Limits.byteArray, Plain.ByteArray.File.Limits.scalar]; omega
  have counts := mask_count mask
  have nullCap : i.numNulls ≤ i.numValues := by omega
  have present : mask.count true = i.numValues - i.numNulls := by omega
  change ScalarPage.prepare p l _ = _
  simp only [ScalarPage.prepare, ScalarPage.prepareFor, valid, bind, Except.bind]
  change ScalarPage.prepareV2 p l flat _ _ _ _ _ _ = _
  simp only [ScalarPage.prepareV2, show p.numValues = i.numValues from rfl, show p.codec = 0 from rfl,
    Nat.not_lt.mpr nullCap, rows, parts, validity, present, suffix, ne_eq, not_true_eq_false, ↓reduceIte,
    Except.mapError, bind, Except.bind, pure, Except.pure]

private theorem callback (codec : metadata.codec = 0) (sections : Sections layout source frame mask scalars)
    (fits : PageFits limits.column frame.value) :
    decodeByteArray limits layout leaf metadata frame.value (FlatColumn.frameBody source frame) =
      ((do
        let values ← (Plain.ByteArray.decode limits.byteArray.values (mask.count true)
          (.ofList scalars)).mapError ScalarPage.Error.plain
        (FlatPage.reconstruct mask values).mapError ScalarPage.Error.levels) :
        Except ScalarPage.Error (List (Option Bytes))).mapError Plain.ByteArray.File.PageError.scalar := by
  obtain ⟨_, p, params, prep⟩ := prepared sections fits
  simp [decodeByteArray, Plain.ByteArray.File.decodePage, codec, params, ScalarPage.decode, prep,
    ScalarPage.Kind.readPlain, bind, Except.bind]

private theorem decode_fitting (codec : metadata.codec = 0) (sections : Sections layout source frame mask scalars)
    (fits : PageFits limits.column frame.value) :
    decodeByteArray limits layout leaf metadata frame.value (FlatColumn.frameBody source frame) = .ok slots ↔
      slots.map Option.isSome = mask ∧ scalars = slotWire slots ∧
        ∀ v ∈ slots.filterMap id, v.length < Plain.ByteArray.lengthLimit ∧ v.length ≤ limits.maxValueBytes := by
  rw [callback codec sections fits]
  constructor
  · intro read
    cases h : Plain.ByteArray.decode limits.byteArray.values (mask.count true) (.ofList scalars) with
    | error _ => simp [h, Except.mapError, bind, Except.bind] at read
    | ok values =>
      cases r : FlatPage.reconstruct mask values with
      | error _ => simp [h, r, Except.mapError, bind, Except.bind] at read
      | ok result =>
        simp only [h, r, Except.mapError, bind, Except.bind, Except.ok.injEq] at read
        subst result
        obtain ⟨valid, rfl⟩ := FlatPage.reconstruct_ok_iff.mp r
        obtain ⟨_, exactBytes, _, caps⟩ := Plain.ByteArray.decode_ok_iff.mp h
        exact ⟨valid, by simpa [slotWire] using exactBytes, caps⟩
  · rintro ⟨valid, wire, caps⟩
    have r := FlatPage.reconstruct_ok_iff.mpr ⟨valid, rfl⟩
    have arity := (FlatPage.reconstruct_exists_iff _ _).mp ⟨slots, r⟩
    have h : Plain.ByteArray.decode limits.byteArray.values (mask.count true) (.ofList scalars) =
        .ok (slots.filterMap id) := by
      apply Plain.ByteArray.decode_ok_iff.mpr
      rw [Bytes.length_ofList, Bytes.toList_ofList]
      exact ⟨(prepared sections fits).1, wire, arity.symm, caps⟩
    simp only [h, r, Except.mapError, bind, Except.bind]

private theorem fits_of_decode (codec : metadata.codec = 0) (sections : Sections layout source frame mask scalars)
    (read : decodeByteArray limits layout leaf metadata frame.value (FlatColumn.frameBody source frame) = .ok slots) :
    PageFits limits.column frame.value := by
  obtain ⟨i, _, _, kind, _⟩ := sections
  simp only [decodeByteArray, Plain.ByteArray.File.decodePage, FlatColumn.pageParameters, codec, kind] at read
  generalize h : ScalarPage.decode _ _ _ _ = result at read
  cases result with
  | error _ => contradiction
  | ok _ =>
    obtain ⟨_, _, prep, _⟩ := ScalarPage.decode_sound h
    obtain ⟨_, valid, _⟩ := ScalarPage.prepare_sound prep
    unfold ScalarPage.validate ScalarPage.validateFor at valid
    dsimp only at valid
    split_ifs at valid
    dsimp only [Limits.byteArray, Plain.ByteArray.File.Limits.scalar] at *
    simp only [PageFits, FlatColumn.pageSlots, kind]
    omega

theorem decodeByteArray_iff (codec : metadata.codec = 0) (sections : Sections layout source frame mask scalars) :
    decodeByteArray limits layout leaf metadata frame.value (FlatColumn.frameBody source frame) = .ok slots ↔
      PageFits limits.column frame.value ∧ slots.map Option.isSome = mask ∧ scalars = slotWire slots ∧
        ∀ v ∈ slots.filterMap id, v.length < Plain.ByteArray.lengthLimit ∧ v.length ≤ limits.maxValueBytes := by
  constructor
  · intro read
    have fits := fits_of_decode codec sections read
    exact ⟨fits, (decode_fitting codec sections fits).mp read⟩
  · rintro ⟨fits, rest⟩
    exact (decode_fitting codec sections fits).mpr rest

theorem decodeByteArray_trailing {extra : List UInt8} (codec : metadata.codec = 0)
    (sections : Sections layout source frame (slots.map Option.isSome) (slotWire slots ++ extra))
    (fits : PageFits limits.column frame.value) (nonempty : extra ≠ [])
    (caps : ∀ v ∈ slots.filterMap id, v.length < Plain.ByteArray.lengthLimit ∧ v.length ≤ limits.maxValueBytes) :
    decodeByteArray limits layout leaf metadata frame.value (FlatColumn.frameBody source frame) =
      .error (.scalar (.plain .trailingBytes)) := by
  have arity := (FlatPage.reconstruct_exists_iff _ _).mp
    ⟨slots, FlatPage.reconstruct_ok_iff.mpr ⟨rfl, rfl⟩⟩
  have h := Plain.ByteArray.decode_trailing (limits := limits.byteArray.values) (values := slots.filterMap id)
    nonempty (prepared sections fits).1 caps
  rw [callback codec sections fits, arity, slotWire, h]
  rfl

theorem callbackWire (codec : metadata.codec = 0) (witness : FrameSlots layout source frame slots)
    (fits : PageFits limits.column frame.value) (cap : ∀ v ∈ slots.filterMap id, v.length ≤ limits.maxValueBytes) :
    FlatColumn.CallbackWire (decodeByteArray limits layout) leaf metadata source frame slots := by
  refine ⟨(decodeByteArray_iff codec witness.1).mpr ⟨fits, rfl, rfl, fun v h => ⟨witness.2 v h, cap v h⟩⟩, ?_⟩
  obtain ⟨_, _, _, kind, _, _, _, _, _, len, _⟩ := witness.1
  simpa only [FlatColumn.pageSlots, kind, List.length_map] using len

theorem required (witness : FrameSlots .required source frame slots) :
    slots.map Option.isSome = List.replicate slots.length true := by
  obtain ⟨_, flat, _, _, _, _, _, _, _, len, _, _, _, schema, wire⟩ := witness.1
  have eq : flat = .required := Option.some.inj schema.symm
  subst flat
  simpa only [← len, List.length_map] using wire.2

theorem unique {other : List (Option Bytes)} {bounds : FlatColumn.Limits}
    (fits : PageFits bounds frame.value) (a : FrameSlots layout source frame slots)
    (b : FrameSlots layout source frame other) : slots = other := by
  let l : Limits := { column := bounds, maxValueBytes := Plain.ByteArray.lengthLimit }
  let m : Footer.ColumnMetadata := ⟨.byteArray, [0, 3], [""], 0, 0, 0, 0, 0, none, none, none, none⟩
  let leaf : Footer.SchemaElement := ⟨some .byteArray, none, some layout.repetition, "", none⟩
  have read {xs} (w : FrameSlots layout source frame xs) :=
    (callbackWire (limits := l) (leaf := leaf) (metadata := m) rfl w fits (fun v h => (w.2 v h).le)).1
  exact Except.ok.inj ((read a).symm.trans (read b))

theorem columnWire {snapshot : Snapshot.Checked} {name : String}
    (binding : FlatColumn.Binding snapshot ⟨name, .byteArray, layout⟩)
    {index : Nat} {group : Footer.RowGroup} {c : Footer.ColumnChunk} {span : Footer.Span}
    {frames : List Page.Frame} {pages : List (List (Option Bytes))}
    (groupAt : snapshot.groupAt index = some group)
    (columnAt : group.columns[binding.columnOrdinal]? = some c)
    (path : c.metadata.pathInSchema = [name]) (physical : c.metadata.physicalType = .byteArray)
    (rows : c.metadata.numValues = group.numRows) (codec : c.metadata.codec = 0)
    (extent : Page.columnSpan snapshot.footer.start c.metadata = some span)
    (framed : Page.HeaderWire.ChunkFrames limits.column.framing snapshot.bytes span frames)
    (witnesses : List.Forall₂ (fun f xs => FrameSlots layout snapshot.bytes f xs ∧
      PageFits limits.column f.value ∧ ∀ v ∈ xs.filterMap id, v.length ≤ limits.maxValueBytes) frames pages)
    (count : pages.flatten.length = group.numRows.toNat) :
    WholeFile.Ordered.ColumnWire limits index group (name, .byteArray layout) binding pages.flatten := by
  have callbacks : List.Forall₂ (FlatColumn.CallbackWire (decodeByteArray limits layout) binding.leaf
      c.metadata snapshot.bytes) frames pages :=
    List.Forall₂.imp (fun _ _ w => callbackWire codec w.1 w.2.1 w.2.2) witnesses
  refine ⟨c, span, frames, pages, groupAt, columnAt, by simpa [binding.leafName] using path,
    physical, rows, codec, extent, Page.HeaderWire.readChunk_wire framed, ?_, callbacks, rfl, count⟩
  rw [← count]
  clear framed witnesses count
  induction callbacks with
  | nil => rfl
  | cons w _ ih => simp only [List.map_cons, List.sum_cons, Function.comp_apply, List.flatten_cons,
      List.length_append, w.2, ih]

end Silmaril.Proofs.Formats.Parquet.Int32ByteArrayGroup.V2Plain.ByteArray
