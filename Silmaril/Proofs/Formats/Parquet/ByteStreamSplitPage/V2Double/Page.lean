module

public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Double.Defs
import Silmaril.Formats.Parquet.ByteStreamSplit.Thms
import Silmaril.Formats.Parquet.ByteStreamSplitPage.Thms
import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Float.Thms
import Silmaril.Formats.Parquet.FlatPage.Thms
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms
import Silmaril.Prelude.Bytes.Digits.Thms

namespace Silmaril.Proofs.Formats.Parquet.ByteStreamSplitPage.V2Double

open Silmaril.Formats Silmaril.Formats.Parquet
open ByteStreamSplitPage.V2Double
open ByteStreamSplitPage.V2Float (Sections prepared)

private theorem word (w : UInt64) : Plain.readUInt64Word (Plain.writeUInt64Word w) = w := by
  rw [Plain.readUInt64Word, Plain.writeUInt64Word, KBytes.leVal_unpack,
    Nat.mod_eq_of_lt (by simpa using w.toNat_lt)]
  simp

public theorem decode_lanes {l : ByteStreamSplit.Limits} {raw : List UInt8} {ws : List UInt64}
    (lanes : Lanes raw ws) (width : 8 ≤ l.width) (small : ws.length < 2^31)
    (values : ws.length ≤ l.values) (bytes : 8 * ws.length ≤ l.bytes) :
    ByteStreamSplit.decode .doubleBits l ws.length (.ofList raw) = .ok ws := by
  have size : (Bytes.ofList raw).length = 8 * ws.length := by simpa using lanes.extent
  have admitted : ByteStreamSplit.Admission l 8 ws.length (.ofList raw) :=
    ⟨by decide, by decide, width, small, values, by rw [size]; exact bytes, size⟩
  have read := ByteStreamSplit.decodeWords_ok_iff.mpr ⟨admitted, lanes.order⟩
  simp [ByteStreamSplit.decode, ByteStreamSplit.Kind.width, ByteStreamSplit.Kind.readWord,
    read, Except.map, List.map_map, Function.comp_def, word]

variable {layout : FlatColumn.Layout} {s : Bytes} {f : Page.Frame}

private theorem counts (xs : List Bool) : xs.count true + xs.count false = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp_all <;> omega

variable {l : ByteStreamSplitPage.Limits} {xs : List (Option UInt64)} {leaf : Footer.SchemaElement}

private theorem present (xs : List (Option UInt64)) :
    (xs.map Option.isSome).count true = (xs.filterMap id).length :=
  (FlatPage.reconstruct_exists_iff _ _).mp ⟨xs, FlatPage.reconstruct_ok_iff.mpr ⟨rfl, rfl⟩⟩

public theorem extent (w : FrameSlots l layout s f xs) :
    ∃ h : Page.DataV2, f.value.kind = .dataV2 h ∧
      h.encoding = 9 ∧ h.repetitionBytes = 0 ∧ h.numRows = xs.length ∧ h.numValues = xs.length ∧
      h.numNulls = (xs.map Option.isSome).count false ∧
      (xs.filterMap id).length = h.numValues - h.numNulls ∧
      f.value.uncompressedSize = f.value.compressedSize ∧
      f.value.compressedSize = h.definitionBytes + 8 * (h.numValues - h.numNulls) ∧
      Lanes ((FlatColumn.frameBody s f).toList.drop h.definitionBytes) (xs.filterMap id) ∧
      (layout = .required → h.definitionBytes = 0 ∧ h.numNulls = 0) := by
  obtain ⟨raw, ⟨defs, flat, flag, hdr, body, level, mask, _⟩, lanes⟩ := w.sections
  have total := counts (xs.map Option.isSome)
  rw [present] at total
  have n : (xs.filterMap id).length = (xs.map Option.isSome).length - (xs.map Option.isSome).count false := by
    omega
  rw [hdr]
  refine ⟨_, rfl, rfl, rfl, List.length_map .., List.length_map .., rfl, n, rfl, ?_, ?_, ?_⟩
  · rw [lanes.extent, n]
  · simpa [body] using lanes
  · intro req
    subst layout
    have eq : flat = .required := Option.some.inj level.symm
    subst flat
    obtain ⟨empty, ones⟩ := mask
    exact ⟨by simp [empty], by rw [ones]; simp [List.count_replicate]⟩

public theorem decode_wire (physical : leaf.physicalType = some .double)
    (arity : leaf.numChildren.getD 0 = 0) (w : FrameSlots l layout s f xs) :
    xs.length = FlatColumn.pageSlots f.value ∧
    ∃ a, FlatColumn.pageParameters layout 0 f.value = some a ∧
      ByteStreamSplitPage.decode leaf .double a l (FlatColumn.frameBody s f) = .ok ⟨.doubleBits, xs⟩ := by
  obtain ⟨raw, parts, lanes⟩ := w.sections
  obtain ⟨a, params, _, prep⟩ := prepared parts
  obtain ⟨_, _, _, header, _, _, _, _, _, _, run, _⟩ := parts
  refine ⟨by simp [header, FlatColumn.pageSlots], a, params, ByteStreamSplitPage.decode_ok_iff.mpr ?_⟩
  have small : (xs.filterMap id).length < 2^31 :=
    Nat.lt_of_le_of_lt (List.length_filterMap_le id xs) (by simpa [Hybrid.runLimit] using run)
  refine ⟨_, xs.filterMap id, by simp [ByteStreamSplitPage.selectKind, physical, arity], prep, ?_, rfl, rfl⟩
  rw [present]
  exact decode_lanes lanes w.width small w.values w.bytes

public theorem wrong_extent {mask : List Bool} {raw : List UInt8}
    (physical : leaf.physicalType = some .double) (arity : leaf.numChildren.getD 0 = 0)
    (parts : Sections l.page layout s f mask raw)
    (width : 8 ≤ l.scalars.width) (values : mask.count true ≤ l.scalars.values)
    (bytes : raw.length ≤ l.scalars.bytes) (wrong : raw.length ≠ 8 * mask.count true) :
    ∃ a, FlatColumn.pageParameters layout 0 f.value = some a ∧
      ByteStreamSplitPage.decode leaf .double a l (FlatColumn.frameBody s f) =
        .error (.scalar (if raw.length < 8 * mask.count true then .truncated else .trailingBytes)) := by
  obtain ⟨a, params, _, prep⟩ := prepared parts
  obtain ⟨_, _, _, _, _, _, _, _, _, _, run, _⟩ := parts
  have small : mask.count true < ByteStreamSplit.signedSizeLimit := by
    have := counts mask
    change mask.length < ByteStreamSplit.signedSizeLimit at run
    omega
  refine ⟨a, params, ?_⟩
  simp [ByteStreamSplitPage.decode, ByteStreamSplitPage.selectKind, physical, arity, prep,
    ByteStreamSplit.decode, ByteStreamSplit.Kind.width, ByteStreamSplit.decodeWords,
    show ¬ByteStreamSplit.signedSizeLimit ≤ 8 by decide, Nat.not_lt.mpr width, Nat.not_le.mpr small,
    Nat.not_lt.mpr values, Nat.not_lt.mpr bytes, wrong, bind, Except.bind, Except.mapError]
  by_cases h : raw.length < 8 * mask.count true <;> simp [h, Except.map]

public theorem unique {ys : List (Option UInt64)}
    (left : FrameSlots l layout s f xs) (right : FrameSlots l layout s f ys) : xs = ys := by
  let leaf : Footer.SchemaElement := ⟨some .double, none, some layout.repetition, "", none⟩
  obtain ⟨_, a, ha, da⟩ := decode_wire (leaf := leaf) rfl rfl left
  obtain ⟨_, b, hb, db⟩ := decode_wire (leaf := leaf) rfl rfl right
  cases Option.some.inj (ha.symm.trans hb)
  cases Except.ok.inj (da.symm.trans db)
  rfl

public theorem short_bytes (physical : leaf.physicalType = some .double)
    (arity : leaf.numChildren.getD 0 = 0) (w : FrameSlots l layout s f xs)
    {cap : Nat} (short : cap < 8 * (xs.filterMap id).length) :
    ∃ a, FlatColumn.pageParameters layout 0 f.value = some a ∧
      ByteStreamSplitPage.decode leaf .double a { l with scalars.bytes := cap } (FlatColumn.frameBody s f) =
        .error (.scalar .byteLimit) := by
  obtain ⟨raw, parts, lanes⟩ := w.sections
  obtain ⟨a, params, _, prep⟩ := prepared parts
  obtain ⟨_, _, _, _, _, _, _, _, _, _, run, _⟩ := parts
  have small : (xs.filterMap id).length < ByteStreamSplit.signedSizeLimit :=
    Nat.lt_of_le_of_lt (List.length_filterMap_le id xs)
      (by simpa [Hybrid.runLimit, ByteStreamSplit.signedSizeLimit] using run)
  refine ⟨a, params, ?_⟩
  simp [ByteStreamSplitPage.decode, ByteStreamSplitPage.selectKind, physical, arity, prep, present,
    ByteStreamSplit.decode, ByteStreamSplit.Kind.width, ByteStreamSplit.decodeWords, lanes.extent,
    show ¬ByteStreamSplit.signedSizeLimit ≤ 8 by decide, Nat.not_lt.mpr w.width, Nat.not_le.mpr small,
    Nat.not_lt.mpr w.values, short, bind, Except.bind, Except.map, Except.mapError]

variable {span : Footer.Span} {fs : List Page.Frame} {pages : List (List (Option UInt64))}

public theorem readChunk_wire {framing : Page.Limits}
    (physical : leaf.physicalType = some .double) (arity : leaf.numChildren.getD 0 = 0)
    (framed : Page.HeaderWire.ChunkFrames framing s span fs)
    (slots : List.Forall₂ (FrameSlots l layout s) fs pages) :
    Page.readChunk framing s span = .ok fs ∧
    (fs.map (FlatColumn.pageSlots ∘ Page.Frame.value)).sum = pages.flatten.length ∧
    List.Forall₂ (fun f xs => ∃ a, FlatColumn.pageParameters layout 0 f.value = some a ∧
      ByteStreamSplitPage.decode leaf .double a l (FlatColumn.frameBody s f) = .ok ⟨.doubleBits, xs⟩) fs pages := by
  refine ⟨Page.HeaderWire.readChunk_wire framed, ?_⟩
  clear framed
  induction slots with
  | nil => exact ⟨rfl, .nil⟩
  | cons first rest ih =>
    obtain ⟨count, decoded⟩ := decode_wire physical arity first
    exact ⟨by simp [count, ih.1], .cons decoded ih.2⟩

end Silmaril.Proofs.Formats.Parquet.ByteStreamSplitPage.V2Double
