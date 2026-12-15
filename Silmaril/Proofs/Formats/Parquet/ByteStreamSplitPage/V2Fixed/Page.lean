module

public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Fixed.Defs
import Silmaril.Formats.Parquet.ByteStreamSplitPage.Thms
import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Float.Thms
import Silmaril.Formats.Parquet.ByteStreamSplit.Thms
import Silmaril.Formats.Parquet.FlatPage.Thms
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms

namespace Silmaril.Proofs.Formats.Parquet.ByteStreamSplitPage.V2Fixed

open Silmaril.Formats Silmaril.Formats.Parquet
open ByteStreamSplitPage.V2Fixed
open ByteStreamSplitPage.V2Float (Sections prepared)

variable {width : Nat} {leaf : Footer.SchemaElement} {layout : FlatColumn.Layout}

public theorem select (h : Leaf leaf layout width) :
    ByteStreamSplitPage.selectKind leaf .fixedLenByteArray = .ok (.fixedLenBytes width) := by
  simp [ByteStreamSplitPage.selectKind, h.physical, h.arity, h.declared, h.positive, h.bounded]

public theorem invalid_width (physical : leaf.physicalType = some .fixedLenByteArray)
    (arity : leaf.numChildren.getD 0 = 0)
    (invalid : ∀ n, leaf.typeLength = some n → n ≤ 0 ∨ (ByteStreamSplit.signedSizeLimit : Int) ≤ n)
    (a : ScalarPage.Parameters) (l : ByteStreamSplitPage.Limits) (body : Bytes) :
    ByteStreamSplitPage.decode leaf .fixedLenByteArray a l body = .error .invalidFixedWidth := by
  have bad : ByteStreamSplitPage.selectKind leaf .fixedLenByteArray = .error .invalidFixedWidth := by
    cases h : leaf.typeLength with
    | none => simp [ByteStreamSplitPage.selectKind, physical, arity, h]
    | some n =>
      have bounds := invalid n h
      have no : ¬(0 < n ∧ n < (ByteStreamSplit.signedSizeLimit : Int)) := by omega
      simp [ByteStreamSplitPage.selectKind, physical, arity, h, no]
  simp [ByteStreamSplitPage.decode, bad, bind, Except.bind]

public theorem laneOrder {raw : List UInt8} {cells : List Bytes} (h : Lanes width raw cells) :
    ByteStreamSplit.LaneOrder width cells.length (.ofList raw) (cells.map Bytes.toList) := by
  refine ⟨List.length_map .., ?_, ?_⟩
  · intro i hi
    simpa using (h.2 ⟨i, by simpa using hi⟩).1
  · intro i hi j hj
    simpa using (h.2 ⟨i, by simpa using hi⟩).2 ⟨j, hj⟩

public theorem decode_lanes {l : ByteStreamSplit.Limits} {raw : List UInt8} {cells : List Bytes}
    (lanes : Lanes width raw cells) (positive : 0 < width) (bounded : width < ByteStreamSplit.signedSizeLimit)
    (cap : width ≤ l.width) (small : cells.length < 2^31)
    (values : cells.length ≤ l.values) (bytes : width * cells.length ≤ l.bytes) :
    ByteStreamSplit.decode (.fixedLenBytes width) l cells.length (.ofList raw) = .ok cells := by
  have admissible : ByteStreamSplit.Admission l width cells.length (.ofList raw) :=
    ⟨positive, bounded, cap, small, values, by simpa [lanes.1] using bytes, by simp [lanes.1]⟩
  have read := ByteStreamSplit.decodeWords_ok_iff.mpr ⟨admissible, laneOrder lanes⟩
  simp [ByteStreamSplit.decode, ByteStreamSplit.Kind.width, ByteStreamSplit.Kind.readWord,
    read, Except.map, List.map_map, Function.comp_def]

variable {s : Bytes} {f : Page.Frame}
  {l : ByteStreamSplitPage.Limits} {xs : List (Option Bytes)}

private theorem present (xs : List (Option Bytes)) :
    (xs.map Option.isSome).count true = (xs.filterMap id).length :=
  (FlatPage.reconstruct_exists_iff _ _).mp ⟨xs, FlatPage.reconstruct_ok_iff.mpr ⟨rfl, rfl⟩⟩

public theorem extent (w : FrameSlots width l layout s f xs) :
    ∃ h : Page.DataV2, f.value.kind = .dataV2 h ∧
      h.encoding = 9 ∧ h.repetitionBytes = 0 ∧ h.numRows = xs.length ∧ h.numValues = xs.length ∧
      h.numNulls = (xs.map Option.isSome).count false ∧
      (xs.filterMap id).length = h.numValues - h.numNulls ∧
      f.value.uncompressedSize = f.value.compressedSize ∧
      f.value.compressedSize = h.definitionBytes + width * (h.numValues - h.numNulls) ∧
      Lanes width ((FlatColumn.frameBody s f).toList.drop h.definitionBytes) (xs.filterMap id) ∧
      (layout = .required → h.definitionBytes = 0 ∧ h.numNulls = 0) := by
  obtain ⟨raw, ⟨defs, flat, flag, hdr, body, level, mask, _⟩, lanes⟩ := w.sections
  have counts (bs : List Bool) : bs.count true + bs.count false = bs.length := by
    induction bs with
    | nil => rfl
    | cons x bs ih => cases x <;> simp_all <;> omega
  have total := counts (xs.map Option.isSome)
  rw [present] at total
  have n : (xs.filterMap id).length = (xs.map Option.isSome).length - (xs.map Option.isSome).count false := by
    omega
  rw [hdr]
  refine ⟨_, rfl, rfl, rfl, List.length_map .., List.length_map .., rfl, n, rfl, ?_, ?_, ?_⟩
  · rw [lanes.1, n]
  · simpa [body] using lanes
  · intro req
    subst layout
    have eq : flat = .required := Option.some.inj level.symm
    subst flat
    obtain ⟨empty, ones⟩ := mask
    exact ⟨by simp [empty], by rw [ones]; simp [List.count_replicate]⟩

public theorem decode_wire (field : Leaf leaf layout width)
    (w : FrameSlots width l layout s f xs) :
    xs.length = FlatColumn.pageSlots f.value ∧
    ∃ a, FlatColumn.pageParameters layout 0 f.value = some a ∧
      ByteStreamSplitPage.decode leaf .fixedLenByteArray a l (FlatColumn.frameBody s f) =
        .ok ⟨.fixedLenBytes width, xs⟩ := by
  obtain ⟨raw, parts, lanes⟩ := w.sections
  obtain ⟨a, params, _, prep⟩ := prepared parts
  obtain ⟨_, _, _, header, _, _, _, _, _, _, run, _⟩ := parts
  refine ⟨by simp [header, FlatColumn.pageSlots], a, params, ByteStreamSplitPage.decode_ok_iff.mpr ?_⟩
  have small : (xs.filterMap id).length < 2^31 :=
    Nat.lt_of_le_of_lt (List.length_filterMap_le id xs) (by simpa [Hybrid.runLimit] using run)
  refine ⟨_, xs.filterMap id, select field, prep, ?_, rfl, rfl⟩
  rw [present]
  exact decode_lanes lanes field.positive field.bounded w.widthCap small w.values w.bytes

public theorem cell_width (w : FrameSlots width l layout s f xs) {c : Bytes} (hc : some c ∈ xs) :
    c.length = width := by
  obtain ⟨_, _, lanes⟩ := w.sections
  have mem : c ∈ xs.filterMap id := List.mem_filterMap.mpr ⟨some c, hc, rfl⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
  exact (lanes.2 ⟨i, hi⟩).1

public theorem unique {ys : List (Option Bytes)} (field : Leaf leaf layout width)
    (left : FrameSlots width l layout s f xs) (right : FrameSlots width l layout s f ys) : xs = ys := by
  obtain ⟨_, a, ha, da⟩ := decode_wire field left
  obtain ⟨_, b, hb, db⟩ := decode_wire field right
  cases Option.some.inj (ha.symm.trans hb)
  cases Except.ok.inj (da.symm.trans db)
  rfl

public theorem wrong_extent {mask : List Bool} {raw : List UInt8}
    (field : Leaf leaf layout width)
    (parts : Sections l.page layout s f mask raw)
    (cap : width ≤ l.scalars.width) (values : mask.count true ≤ l.scalars.values)
    (bytes : raw.length ≤ l.scalars.bytes) (wrong : raw.length ≠ width * mask.count true) :
    ∃ a, FlatColumn.pageParameters layout 0 f.value = some a ∧
      ByteStreamSplitPage.decode leaf .fixedLenByteArray a l (FlatColumn.frameBody s f) =
        .error (.scalar (if raw.length < width * mask.count true then .truncated else .trailingBytes)) := by
  obtain ⟨a, params, _, prep⟩ := prepared parts
  obtain ⟨_, _, _, _, _, _, _, _, _, _, run, _⟩ := parts
  have small : mask.count true < ByteStreamSplit.signedSizeLimit := Nat.lt_of_le_of_lt List.count_le_length run
  refine ⟨a, params, ?_⟩
  simp [ByteStreamSplitPage.decode, select field, prep,
    ByteStreamSplit.decode, ByteStreamSplit.Kind.width, ByteStreamSplit.decodeWords,
    Nat.ne_of_gt field.positive, Nat.not_le.mpr field.bounded, Nat.not_lt.mpr cap, Nat.not_le.mpr small,
    Nat.not_lt.mpr values, Nat.not_lt.mpr bytes, wrong, bind, Except.bind, Except.mapError]
  by_cases h : raw.length < width * mask.count true <;> simp [h, Except.map]

public theorem width_limit {mask : List Bool} {raw : List UInt8}
    (field : Leaf leaf layout width) (parts : Sections l.page layout s f mask raw)
    (short : l.scalars.width < width) :
    ∃ a, FlatColumn.pageParameters layout 0 f.value = some a ∧
      ByteStreamSplitPage.decode leaf .fixedLenByteArray a l (FlatColumn.frameBody s f) =
        .error (.scalar .widthLimit) := by
  obtain ⟨a, params, _, prep⟩ := prepared parts
  refine ⟨a, params, ?_⟩
  simp [ByteStreamSplitPage.decode, select field, prep, ByteStreamSplit.decode, ByteStreamSplit.Kind.width,
    ByteStreamSplit.decodeWords, Nat.ne_of_gt field.positive, Nat.not_le.mpr field.bounded, short,
    bind, Except.bind, Except.mapError, Except.map]

public theorem short_bytes (field : Leaf leaf layout width)
    (w : FrameSlots width l layout s f xs)
    {cap : Nat} (short : cap < width * (xs.filterMap id).length) :
    ∃ a, FlatColumn.pageParameters layout 0 f.value = some a ∧
      ByteStreamSplitPage.decode leaf .fixedLenByteArray a { l with scalars.bytes := cap } (FlatColumn.frameBody s f) =
        .error (.scalar .byteLimit) := by
  obtain ⟨raw, parts, lanes⟩ := w.sections
  obtain ⟨a, params, _, prep⟩ := prepared parts
  obtain ⟨_, _, _, _, _, _, _, _, _, _, run, _⟩ := parts
  have small : (xs.filterMap id).length < ByteStreamSplit.signedSizeLimit :=
    Nat.lt_of_le_of_lt (List.length_filterMap_le id xs)
      (by simpa [Hybrid.runLimit, ByteStreamSplit.signedSizeLimit] using run)
  refine ⟨a, params, ?_⟩
  have size : raw.length = width * (xs.filterMap id).length := lanes.1
  simp [ByteStreamSplitPage.decode, select field, prep, present,
    ByteStreamSplit.decode, ByteStreamSplit.Kind.width, ByteStreamSplit.decodeWords, size,
    Nat.ne_of_gt field.positive, Nat.not_le.mpr field.bounded, Nat.not_lt.mpr w.widthCap, Nat.not_le.mpr small,
    Nat.not_lt.mpr w.values, short, bind, Except.bind, Except.map, Except.mapError]

variable {span : Footer.Span} {fs : List Page.Frame} {pages : List (List (Option Bytes))}

public theorem readChunk_wire {framing : Page.Limits}
    (field : Leaf leaf layout width)
    (framed : Page.HeaderWire.ChunkFrames framing s span fs)
    (slots : List.Forall₂ (FrameSlots width l layout s) fs pages) :
    Page.readChunk framing s span = .ok fs ∧ Page.Chain span span.start span.stop fs ∧
    (fs.map (FlatColumn.pageSlots ∘ Page.Frame.value)).sum = pages.flatten.length ∧
    List.Forall₂ (fun f xs => ∃ a, FlatColumn.pageParameters layout 0 f.value = some a ∧
      ByteStreamSplitPage.decode leaf .fixedLenByteArray a l (FlatColumn.frameBody s f) =
        .ok ⟨.fixedLenBytes width, xs⟩) fs pages := by
  refine ⟨Page.HeaderWire.readChunk_wire framed, framed.2.2.2.toChain, ?_⟩
  clear framed
  induction slots with
  | nil => exact ⟨rfl, .nil⟩
  | cons first rest ih =>
    obtain ⟨count, decoded⟩ := decode_wire field first
    exact ⟨by simp [count, ih.1], .cons decoded ih.2⟩

end Silmaril.Proofs.Formats.Parquet.ByteStreamSplitPage.V2Fixed
