module

public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int32.Defs
import Silmaril.Formats.Parquet.ByteStreamSplitPage.Thms
import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Float.Thms
import Silmaril.Formats.Parquet.FlatPage.Thms
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms

namespace Silmaril.Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int32

open Silmaril.Formats Silmaril.Formats.Parquet
open ByteStreamSplitPage.V2Int32
open ByteStreamSplitPage.V2Float (Sections prepared)

public theorem decode_signed (l : ByteStreamSplit.Limits) (n : Nat) (s : Bytes) :
    ByteStreamSplit.decode .int32 l n s =
      (ByteStreamSplit.decode .floatBits l n s).map (List.map UInt32.toInt32) := by
  unfold ByteStreamSplit.decode
  simp only [ByteStreamSplit.Kind.width, ByteStreamSplit.Kind.readWord]
  cases ByteStreamSplit.decodeWords l 4 n s <;> simp [Except.map, List.map_map, Function.comp_def]

public theorem decode_lanes {l : ByteStreamSplit.Limits} {raw : List UInt8} {ws : List Int32}
    (lanes : Lanes raw ws) (width : 4 ≤ l.width) (small : ws.length < 2^31)
    (values : ws.length ≤ l.values) (bytes : 4 * ws.length ≤ l.bytes) :
    ByteStreamSplit.decode .int32 l ws.length (.ofList raw) = .ok ws := by
  have read := ByteStreamSplitPage.V2Float.decode_lanes (ws.map Int32.toUInt32) width
    (by simpa using small) (by simpa using values) (by simpa using bytes)
  simp only [List.length_map] at read
  rw [decode_signed, show raw = _ from lanes, read]
  simp only [Except.map, List.map_map]
  exact congrArg Except.ok (List.map_id ws)

variable {layout : FlatColumn.Layout} {s : Bytes} {f : Page.Frame}
  {l : ByteStreamSplitPage.Limits} {xs : List (Option Int32)} {leaf : Footer.SchemaElement}

private theorem present (xs : List (Option Int32)) :
    (xs.map Option.isSome).count true = (xs.filterMap id).length :=
  (FlatPage.reconstruct_exists_iff _ _).mp ⟨xs, FlatPage.reconstruct_ok_iff.mpr ⟨rfl, rfl⟩⟩

public theorem extent (w : FrameSlots l layout s f xs) :
    ∃ h : Page.DataV2, f.value.kind = .dataV2 h ∧
      h.encoding = 9 ∧ h.repetitionBytes = 0 ∧ h.numRows = xs.length ∧ h.numValues = xs.length ∧
      h.numNulls = (xs.map Option.isSome).count false ∧
      (xs.filterMap id).length = h.numValues - h.numNulls ∧
      f.value.uncompressedSize = f.value.compressedSize ∧
      f.value.compressedSize = h.definitionBytes + 4 * (h.numValues - h.numNulls) ∧
      Lanes ((FlatColumn.frameBody s f).toList.drop h.definitionBytes) (xs.filterMap id) ∧
      (layout = .required → h.definitionBytes = 0 ∧ h.numNulls = 0) := by
  let bits := xs.map (Option.map Int32.toUInt32)
  have mask : bits.map Option.isSome = xs.map Option.isSome := by
    simp [bits, List.map_map, Function.comp_def]
  have vals : bits.filterMap id = (xs.filterMap id).map Int32.toUInt32 := by
    simp [bits, List.map_filterMap, Function.comp_def]
  obtain ⟨raw, sections, lanes⟩ := w.sections
  have u : ByteStreamSplitPage.V2Float.FrameSlots l layout s f bits :=
    ⟨by rw [mask, vals, ← show raw = _ from lanes]; exact sections,
      w.width, by simpa [vals] using w.values, by simpa [vals] using w.bytes⟩
  obtain ⟨h, kind, facts⟩ := u.extent
  refine ⟨h, kind, ?_⟩
  obtain ⟨_, _, _, header, _⟩ := sections
  rw [header] at kind
  cases Page.Kind.dataV2.inj kind
  refine ⟨rfl, rfl, List.length_map .., List.length_map .., rfl, ?_⟩
  simpa only [vals, List.length_map, Lanes] using facts

public theorem decode_wire (physical : leaf.physicalType = some .int32)
    (arity : leaf.numChildren.getD 0 = 0) (w : FrameSlots l layout s f xs) :
    xs.length = FlatColumn.pageSlots f.value ∧
    ∃ a, FlatColumn.pageParameters layout 0 f.value = some a ∧
      ByteStreamSplitPage.decode leaf .int32 a l (FlatColumn.frameBody s f) = .ok ⟨.int32, xs⟩ := by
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
    (physical : leaf.physicalType = some .int32) (arity : leaf.numChildren.getD 0 = 0)
    (parts : Sections l.page layout s f mask raw)
    (width : 4 ≤ l.scalars.width) (values : mask.count true ≤ l.scalars.values)
    (bytes : raw.length ≤ l.scalars.bytes) (wrong : raw.length ≠ 4 * mask.count true) :
    ∃ a, FlatColumn.pageParameters layout 0 f.value = some a ∧
      ByteStreamSplitPage.decode leaf .int32 a l (FlatColumn.frameBody s f) =
        .error (.scalar (if raw.length < 4 * mask.count true then .truncated else .trailingBytes)) := by
  obtain ⟨a, params, _, prep⟩ := prepared parts
  obtain ⟨_, _, _, _, _, _, _, _, _, _, run, _⟩ := parts
  have small : mask.count true < ByteStreamSplit.signedSizeLimit := Nat.lt_of_le_of_lt List.count_le_length run
  refine ⟨a, params, ?_⟩
  simp [ByteStreamSplitPage.decode, ByteStreamSplitPage.selectKind, physical, arity, prep,
    ByteStreamSplit.decode, ByteStreamSplit.Kind.width, ByteStreamSplit.decodeWords,
    show ¬ByteStreamSplit.signedSizeLimit ≤ 4 by decide, Nat.not_lt.mpr width, Nat.not_le.mpr small,
    Nat.not_lt.mpr values, Nat.not_lt.mpr bytes, wrong, bind, Except.bind, Except.mapError]
  by_cases h : raw.length < 4 * mask.count true <;> simp [h, Except.map]

public theorem unique {ys : List (Option Int32)}
    (left : FrameSlots l layout s f xs) (right : FrameSlots l layout s f ys) : xs = ys := by
  let leaf : Footer.SchemaElement := ⟨some .int32, none, some layout.repetition, "", none⟩
  obtain ⟨_, a, ha, da⟩ := decode_wire (leaf := leaf) rfl rfl left
  obtain ⟨_, b, hb, db⟩ := decode_wire (leaf := leaf) rfl rfl right
  cases Option.some.inj (ha.symm.trans hb)
  cases Except.ok.inj (da.symm.trans db)
  rfl

public theorem short_bytes (physical : leaf.physicalType = some .int32)
    (arity : leaf.numChildren.getD 0 = 0) (w : FrameSlots l layout s f xs)
    {cap : Nat} (short : cap < 4 * (xs.filterMap id).length) :
    ∃ a, FlatColumn.pageParameters layout 0 f.value = some a ∧
      ByteStreamSplitPage.decode leaf .int32 a { l with scalars.bytes := cap } (FlatColumn.frameBody s f) =
        .error (.scalar .byteLimit) := by
  obtain ⟨raw, parts, lanes⟩ := w.sections
  obtain ⟨a, params, _, prep⟩ := prepared parts
  obtain ⟨_, _, _, _, _, _, _, _, _, _, run, _⟩ := parts
  have small : (xs.filterMap id).length < ByteStreamSplit.signedSizeLimit :=
    Nat.lt_of_le_of_lt (List.length_filterMap_le id xs)
      (by simpa [Hybrid.runLimit, ByteStreamSplit.signedSizeLimit] using run)
  refine ⟨a, params, ?_⟩
  have size : raw.length = 4 * (xs.filterMap id).length := by
    rw [show raw = _ from lanes, (ByteStreamSplitPage.V2Float.lanes_wire _).1, List.length_map]
  simp [ByteStreamSplitPage.decode, ByteStreamSplitPage.selectKind, physical, arity, prep, present,
    ByteStreamSplit.decode, ByteStreamSplit.Kind.width, ByteStreamSplit.decodeWords, size,
    show ¬ByteStreamSplit.signedSizeLimit ≤ 4 by decide, Nat.not_lt.mpr w.width, Nat.not_le.mpr small,
    Nat.not_lt.mpr w.values, short, bind, Except.bind, Except.map, Except.mapError]

variable {span : Footer.Span} {fs : List Page.Frame} {pages : List (List (Option Int32))}

public theorem readChunk_wire {framing : Page.Limits}
    (physical : leaf.physicalType = some .int32) (arity : leaf.numChildren.getD 0 = 0)
    (framed : Page.HeaderWire.ChunkFrames framing s span fs)
    (slots : List.Forall₂ (FrameSlots l layout s) fs pages) :
    Page.readChunk framing s span = .ok fs ∧ Page.Chain span span.start span.stop fs ∧
    (fs.map (FlatColumn.pageSlots ∘ Page.Frame.value)).sum = pages.flatten.length ∧
    List.Forall₂ (fun f xs => ∃ a, FlatColumn.pageParameters layout 0 f.value = some a ∧
      ByteStreamSplitPage.decode leaf .int32 a l (FlatColumn.frameBody s f) = .ok ⟨.int32, xs⟩) fs pages := by
  refine ⟨Page.HeaderWire.readChunk_wire framed, framed.2.2.2.toChain, ?_⟩
  clear framed
  induction slots with
  | nil => exact ⟨rfl, .nil⟩
  | cons first rest ih =>
    obtain ⟨count, decoded⟩ := decode_wire physical arity first
    exact ⟨by simp [count, ih.1], .cons decoded ih.2⟩

end Silmaril.Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int32
