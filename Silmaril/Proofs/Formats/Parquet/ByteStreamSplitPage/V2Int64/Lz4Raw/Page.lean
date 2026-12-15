module

public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Lz4Raw.Defs
import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Thms
import Silmaril.Formats.Parquet.ByteStreamSplitPage.Thms
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms
import Silmaril.Formats.Parquet.PageBody.Thms
import Silmaril.Formats.Parquet.ScalarPage.Thms
import Silmaril.Formats.Parquet.FlatPage.Thms
import all Silmaril.Formats.Parquet.FlatColumn.Defs

namespace Silmaril.Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.Lz4Raw

open Silmaril.Formats Silmaril.Formats.Parquet
open ByteStreamSplitPage.V2Int64 (Lanes decode_lanes)
open ByteStreamSplitPage.V2Int64.Lz4Raw

variable {layout : FlatColumn.Layout} {s : Bytes} {f : Page.Frame}

private theorem counts (xs : List Bool) : xs.count true + xs.count false = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp_all <;> omega

public theorem prepared {l : ScalarPage.Limits} {mask : List Bool} {raw : List UInt8}
    (w : Sections l layout s f mask raw) :
    ∃ a, FlatColumn.pageParameters layout 7 f.value = some a ∧ a.encoding = 9 ∧
      ScalarPage.prepareFor 9 a l (FlatColumn.frameBody s f) = .ok ⟨mask, .ofList raw⟩ := by
  obtain ⟨defs, flat, flag, encoded, header, split, expand, schema, levels, small, fits, stored, expanded,
    run, slots, cap⟩ := w
  let size := defs.length + encoded.length
  let output := defs.length + raw.length
  let a : ScalarPage.Parameters :=
    ⟨⟨size, output⟩, layout.levels, mask.length, 7, 9,
      .v2 (mask.count false) mask.length 0 defs.length (some flag)⟩
  refine ⟨a, by rw [header]; rfl, rfl, ?_⟩
  have extent : (FlatColumn.frameBody s f).length = size := by
    rw [← Bytes.length_toList, split, List.length_append, Bytes.length_toList]
  have valid : ScalarPage.validateFor 9 a l (FlatColumn.frameBody s f) = .ok flat := by
    simp [ScalarPage.validateFor, a, size, output, extent, schema, Nat.not_le.mpr small, Nat.not_le.mpr fits,
      Nat.not_lt.mpr stored, Nat.not_lt.mpr expanded, Nat.not_le.mpr run, Nat.not_lt.mpr slots]
  have parts : ScalarPage.splitV2 a.sizes l.levels.bytes 0 defs.length
      (FlatColumn.frameBody s f) = .ok (defs, encoded) :=
    ScalarPage.splitV2_ok_iff.mpr ⟨rfl, Nat.le_add_right .., Nat.le_add_right .., extent, cap, rfl, split⟩
  have maskRead := FlatPage.readMask_ok_iff.mpr ⟨run, slots, cap, levels⟩
  have suffix : Payload.decode (l.payloadBounds a.sizes defs.length)
      (ScalarPage.v2Codec 7 (some flag)) encoded = .ok raw := by
    cases flag
    · apply (PageBody.decode_specified_iff (codec := .uncompressed) trivial).mpr
      refine ⟨expand, ?_, ?_, ?_, ?_⟩ <;> dsimp [ScalarPage.Limits.payloadBounds, a, size, output] <;> omega
    · apply (PageBody.decode_specified_iff (codec := .lz4Raw) trivial).mpr
      refine ⟨expand, ?_, ?_, ?_, ?_⟩ <;> dsimp [ScalarPage.Limits.payloadBounds, a, size, output] <;> omega
  have total := counts mask
  have nulls : ¬mask.length < mask.count false := by omega
  have present : mask.count true = mask.length - mask.count false := by omega
  simp only [ScalarPage.prepareFor, valid, bind, Except.bind]
  change ScalarPage.prepareV2 a l flat _ _ _ _ _ _ = _
  simp only [ScalarPage.prepareV2, show a.numValues = mask.length from rfl, show a.codec = 7 from rfl,
    nulls, parts, maskRead, present, suffix, ne_eq, not_true_eq_false, ↓reduceIte,
    Except.mapError, bind, Except.bind, pure, Except.pure]

variable {l : ByteStreamSplitPage.Limits} {xs : List (Option Int64)} {leaf : Footer.SchemaElement}

private theorem present (xs : List (Option Int64)) :
    (xs.map Option.isSome).count true = (xs.filterMap id).length :=
  (FlatPage.reconstruct_exists_iff _ _).mp ⟨xs, FlatPage.reconstruct_ok_iff.mpr ⟨rfl, rfl⟩⟩

public theorem extent (w : FrameSlots l layout s f xs) :
    ∃ (h : Page.DataV2) (encoded raw : List UInt8), f.value.kind = .dataV2 h ∧
      h.encoding = 9 ∧ h.repetitionBytes = 0 ∧ h.numRows = xs.length ∧ h.numValues = xs.length ∧
      h.numNulls = (xs.map Option.isSome).count false ∧
      (xs.filterMap id).length = h.numValues - h.numNulls ∧
      f.value.compressedSize = h.definitionBytes + encoded.length ∧
      f.value.uncompressedSize = h.definitionBytes + 8 * (h.numValues - h.numNulls) ∧
      (FlatColumn.frameBody s f).toList.drop h.definitionBytes = encoded ∧
      PageBody.Expands (if h.isCompressed then .lz4Raw else .uncompressed) encoded raw ∧
      Lanes raw (xs.filterMap id) ∧
      (layout = .required → h.definitionBytes = 0 ∧ h.numNulls = 0) := by
  obtain ⟨raw, ⟨defs, flat, flag, encoded, hdr, body, expand, level, mask, _⟩, lanes⟩ := w.sections
  have total := counts (xs.map Option.isSome)
  rw [present] at total
  have n : (xs.filterMap id).length = (xs.map Option.isSome).length - (xs.map Option.isSome).count false := by
    omega
  rw [hdr]
  refine ⟨_, encoded, raw, rfl, rfl, rfl, List.length_map .., List.length_map .., rfl, n, rfl,
    ?_, ?_, expand, lanes, ?_⟩
  · rw [lanes.wire.1, n]
  · simp [body]
  · intro req
    subst layout
    have eq : flat = .required := Option.some.inj level.symm
    subst flat
    obtain ⟨empty, ones⟩ := mask
    exact ⟨by simp [empty], by rw [ones]; simp [List.count_replicate]⟩

public theorem of_raw (w : ByteStreamSplitPage.V2Int64.FrameSlots l layout s f xs)
    {h : Page.DataV2} (v2 : f.value.kind = .dataV2 h) (flag : h.isCompressed = false) :
    FrameSlots l layout s f xs := by
  obtain ⟨raw, ⟨defs, flat, b, hdr, split, schema, levels, small, bounds⟩, lanes⟩ := w.sections
  rw [hdr] at v2
  cases v2
  change b = false at flag
  subst b
  exact ⟨⟨raw, ⟨defs, flat, false, raw, hdr, split, rfl, schema, levels, small, small, bounds⟩, lanes⟩,
    w.width, w.values, w.bytes⟩

public theorem decode_wire (physical : leaf.physicalType = some .int64)
    (arity : leaf.numChildren.getD 0 = 0) (w : FrameSlots l layout s f xs) :
    xs.length = FlatColumn.pageSlots f.value ∧
    ∃ a, FlatColumn.pageParameters layout 7 f.value = some a ∧
      ByteStreamSplitPage.decode leaf .int64 a l (FlatColumn.frameBody s f) = .ok ⟨.int64, xs⟩ := by
  obtain ⟨raw, parts, lanes⟩ := w.sections
  obtain ⟨a, params, _, prep⟩ := prepared parts
  obtain ⟨_, _, _, _, header, _, _, _, _, _, _, _, _, run, _⟩ := parts
  refine ⟨by simp [header, FlatColumn.pageSlots], a, params, ByteStreamSplitPage.decode_ok_iff.mpr ?_⟩
  have small : (xs.filterMap id).length < 2^31 :=
    Nat.lt_of_le_of_lt (List.length_filterMap_le id xs) (by simpa [Hybrid.runLimit] using run)
  refine ⟨_, xs.filterMap id, by simp [ByteStreamSplitPage.selectKind, physical, arity], prep, ?_, rfl, rfl⟩
  rw [present]
  exact decode_lanes lanes w.width small w.values w.bytes

public theorem wrong_extent {mask : List Bool} {raw : List UInt8}
    (physical : leaf.physicalType = some .int64) (arity : leaf.numChildren.getD 0 = 0)
    (parts : Sections l.page layout s f mask raw)
    (width : 8 ≤ l.scalars.width) (values : mask.count true ≤ l.scalars.values)
    (bytes : raw.length ≤ l.scalars.bytes) (wrong : raw.length ≠ 8 * mask.count true) :
    ∃ a, FlatColumn.pageParameters layout 7 f.value = some a ∧
      ByteStreamSplitPage.decode leaf .int64 a l (FlatColumn.frameBody s f) =
        .error (.scalar (if raw.length < 8 * mask.count true then .truncated else .trailingBytes)) := by
  obtain ⟨a, params, _, prep⟩ := prepared parts
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, run, _⟩ := parts
  have small : mask.count true < ByteStreamSplit.signedSizeLimit := Nat.lt_of_le_of_lt List.count_le_length run
  refine ⟨a, params, ?_⟩
  simp [ByteStreamSplitPage.decode, ByteStreamSplitPage.selectKind, physical, arity, prep,
    ByteStreamSplit.decode, ByteStreamSplit.Kind.width, ByteStreamSplit.decodeWords,
    show ¬ByteStreamSplit.signedSizeLimit ≤ 8 by decide, Nat.not_lt.mpr width, Nat.not_le.mpr small,
    Nat.not_lt.mpr values, Nat.not_lt.mpr bytes, wrong, bind, Except.bind, Except.mapError]
  by_cases h : raw.length < 8 * mask.count true <;> simp [h, Except.map]

public theorem short_caps (physical : leaf.physicalType = some .int64)
    (arity : leaf.numChildren.getD 0 = 0) (w : FrameSlots l layout s f xs) (cap : Nat) :
    ∃ a, FlatColumn.pageParameters layout 7 f.value = some a ∧
      (cap < f.value.compressedSize →
        ByteStreamSplitPage.decode leaf .int64 a { l with page.compressedBytes := cap }
          (FlatColumn.frameBody s f) = .error (.page (.payload .compressedLimit))) ∧
      (cap < f.value.uncompressedSize →
        ByteStreamSplitPage.decode leaf .int64 a { l with page.uncompressedBytes := cap }
          (FlatColumn.frameBody s f) = .error (.page (.payload .outputLimit))) := by
  obtain ⟨raw, ⟨defs, _, flag, encoded, hdr, _, _, _, _, small, fits, stored, _⟩, _⟩ := w.sections
  rw [hdr]
  refine ⟨_, rfl, ?_, ?_⟩ <;> intro short <;> dsimp at short
  all_goals
    simp [ByteStreamSplitPage.decode, ByteStreamSplitPage.selectKind, physical, arity,
      ScalarPage.prepareFor, ScalarPage.validateFor, Nat.not_le.mpr small, Nat.not_le.mpr fits,
      Nat.not_lt.mpr stored, short, bind, Except.bind, Except.mapError]

variable {span : Footer.Span} {fs : List Page.Frame} {pages : List (List (Option Int64))}

public theorem readChunk_wire {framing : Page.Limits}
    (physical : leaf.physicalType = some .int64) (arity : leaf.numChildren.getD 0 = 0)
    (framed : Page.HeaderWire.ChunkFrames framing s span fs)
    (slots : List.Forall₂ (FrameSlots l layout s) fs pages) :
    Page.readChunk framing s span = .ok fs ∧ Page.Chain span span.start span.stop fs ∧
    (fs.map (FlatColumn.pageSlots ∘ Page.Frame.value)).sum = pages.flatten.length ∧
    List.Forall₂ (fun f xs => ∃ a, FlatColumn.pageParameters layout 7 f.value = some a ∧
      ByteStreamSplitPage.decode leaf .int64 a l (FlatColumn.frameBody s f) = .ok ⟨.int64, xs⟩) fs pages := by
  refine ⟨Page.HeaderWire.readChunk_wire framed, framed.2.2.2.toChain, ?_⟩
  clear framed
  induction slots with
  | nil => exact ⟨rfl, .nil⟩
  | cons first rest ih =>
    obtain ⟨count, decoded⟩ := decode_wire physical arity first
    exact ⟨by simp [count, ih.1], .cons decoded ih.2⟩

end Silmaril.Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.Lz4Raw
