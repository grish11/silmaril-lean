module

public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Float.Defs
import Silmaril.Formats.Parquet.ByteStreamSplit.Thms
import Silmaril.Formats.Parquet.ByteStreamSplitPage.Thms
import Silmaril.Formats.Parquet.ScalarPage.Thms
import Silmaril.Formats.Parquet.FlatPage.Thms
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import Silmaril.Formats.Parquet.Payload.Uncompressed.Thms
import Silmaril.Prelude.Bytes.Digits.Thms

namespace Silmaril.Proofs.Formats.Parquet.ByteStreamSplitPage.V2Float

open Silmaril.Formats Silmaril.Formats.Parquet
open ByteStreamSplitPage.V2Float

private theorem lane_index (ls : List (List UInt8)) {n : Nat}
    (same : ∀ l ∈ ls, l.length = n) {i : Nat} (hi : i < n) (j : Nat) (hj : j < ls.length) :
    ls.flatten[j * n + i]? = ls[j][i]? := by
  induction ls generalizing j with
  | nil => simp at hj
  | cons l ls ih =>
    have len := same l (by simp)
    rw [List.flatten_cons]
    cases j with
    | zero => simp only [Nat.zero_mul, Nat.zero_add]; exact List.getElem?_append_left (by omega)
    | succ j =>
      rw [Nat.succ_mul, List.getElem?_append_right (by omega), len,
        show j * n + n + i - n = j * n + i by omega]
      exact ih (fun x hx => same x (.tail _ hx)) j (by simpa using hj)

public theorem lanes_wire (ws : List UInt32) :
    (lanes ws).length = 4 * ws.length ∧
      ByteStreamSplit.LaneOrder 4 ws.length (.ofList (lanes ws)) (ws.map Plain.writeUInt32Word) := by
  have width (w : UInt32) : (Plain.writeUInt32Word w).length = 4 := KBytes.length_unpack ..
  have size (l : List UInt8) (h : l ∈ List.ofFn (lane ws)) : l.length = ws.length := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
    exact List.length_map ..
  refine ⟨?_, List.length_map .., ?_, ?_⟩
  · simp [lanes, List.ofFn_succ, lane]; omega
  · intro i hi
    rw [List.getElem_map, width]
  · intro i hi j hj
    have bound : i < ws.length := by simpa using hi
    rw [Bytes.toList_ofList, lanes, lane_index _ size bound j (by simpa using hj), List.getElem_ofFn,
      List.getElem_map, lane, List.getElem?_map, List.getElem?_eq_getElem bound]
    exact List.getElem?_eq_getElem (by rw [width]; exact hj)

private theorem word (w : UInt32) : Plain.readUInt32Word (Plain.writeUInt32Word w) = w := by
  rw [Plain.readUInt32Word, Plain.writeUInt32Word, KBytes.leVal_unpack,
    Nat.mod_eq_of_lt (by simpa using w.toNat_lt)]
  simp

public theorem decode_lanes {l : ByteStreamSplit.Limits} (ws : List UInt32)
    (width : 4 ≤ l.width) (small : ws.length < 2^31)
    (values : ws.length ≤ l.values) (bytes : 4 * ws.length ≤ l.bytes) :
    ByteStreamSplit.decode .floatBits l ws.length (.ofList (lanes ws)) = .ok ws := by
  obtain ⟨size, order⟩ := lanes_wire ws
  have extent : (Bytes.ofList (lanes ws)).length = 4 * ws.length := by simpa using size
  have admitted : ByteStreamSplit.Admission l 4 ws.length (.ofList (lanes ws)) :=
    ⟨by decide, by decide, width, small, values, by rw [extent]; exact bytes, extent⟩
  have read := ByteStreamSplit.decodeWords_ok_iff.mpr ⟨admitted, order⟩
  simp [ByteStreamSplit.decode, ByteStreamSplit.Kind.width, ByteStreamSplit.Kind.readWord,
    read, Except.map, List.map_map, Function.comp_def, word]

variable {layout : FlatColumn.Layout} {s : Bytes} {f : Page.Frame}

private theorem counts (xs : List Bool) : xs.count true + xs.count false = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp_all <;> omega

public theorem prepared {l : ScalarPage.Limits} {mask : List Bool} {raw : List UInt8}
    (w : Sections l layout s f mask raw) :
    ∃ a, FlatColumn.pageParameters layout 0 f.value = some a ∧ a.encoding = 9 ∧
      ScalarPage.prepareFor 9 a l (FlatColumn.frameBody s f) = .ok ⟨mask, .ofList raw⟩ := by
  obtain ⟨defs, flat, flag, header, split, schema, levels, small, stored, expanded, run, slots, cap⟩ := w
  let size := defs.length + raw.length
  let a : ScalarPage.Parameters :=
    ⟨⟨size, size⟩, layout.levels, mask.length, 0, 9,
      .v2 (mask.count false) mask.length 0 defs.length (some flag)⟩
  refine ⟨a, by rw [header]; rfl, rfl, ?_⟩
  have extent : (FlatColumn.frameBody s f).length = size := by
    rw [← Bytes.length_toList, split, List.length_append, Bytes.length_toList]
  have valid : ScalarPage.validateFor 9 a l (FlatColumn.frameBody s f) = .ok flat := by
    simp [ScalarPage.validateFor, a, size, extent, schema, Nat.not_le.mpr small,
      Nat.not_lt.mpr stored, Nat.not_lt.mpr expanded, Nat.not_le.mpr run, Nat.not_lt.mpr slots]
  have parts : ScalarPage.splitV2 a.sizes l.levels.bytes 0 defs.length
      (FlatColumn.frameBody s f) = .ok (defs, raw) :=
    ScalarPage.splitV2_ok_iff.mpr ⟨rfl, Nat.le_add_right .., Nat.le_add_right .., extent, cap, rfl, split⟩
  have maskRead := FlatPage.readMask_ok_iff.mpr ⟨run, slots, cap, levels⟩
  have suffix : Payload.decode (l.payloadBounds a.sizes defs.length)
      (ScalarPage.v2Codec 0 (some flag)) raw = .ok raw := by
    rw [show ScalarPage.v2Codec 0 (some flag) = Payload.Codec.uncompressed.id by cases flag <;> rfl]
    apply Payload.decode_uncompressed
    all_goals dsimp [ScalarPage.Limits.payloadBounds, a, size]; omega
  have total := counts mask
  have nulls : ¬mask.length < mask.count false := by omega
  have present : mask.count true = mask.length - mask.count false := by omega
  simp only [ScalarPage.prepareFor, valid, bind, Except.bind]
  change ScalarPage.prepareV2 a l flat _ _ _ _ _ _ = _
  simp only [ScalarPage.prepareV2, show a.numValues = mask.length from rfl, show a.codec = 0 from rfl,
    nulls, parts, maskRead, present, suffix, ne_eq, not_true_eq_false, ↓reduceIte,
    Except.mapError, bind, Except.bind, pure, Except.pure]

variable {l : ByteStreamSplitPage.Limits} {xs : List (Option UInt32)} {leaf : Footer.SchemaElement}

private theorem present (xs : List (Option UInt32)) :
    (xs.map Option.isSome).count true = (xs.filterMap id).length :=
  (FlatPage.reconstruct_exists_iff _ _).mp ⟨xs, FlatPage.reconstruct_ok_iff.mpr ⟨rfl, rfl⟩⟩

public theorem extent (w : FrameSlots l layout s f xs) :
    ∃ h : Page.DataV2, f.value.kind = .dataV2 h ∧
      (xs.filterMap id).length = h.numValues - h.numNulls ∧
      f.value.uncompressedSize = f.value.compressedSize ∧
      f.value.compressedSize = h.definitionBytes + 4 * (h.numValues - h.numNulls) ∧
      (FlatColumn.frameBody s f).toList.drop h.definitionBytes = lanes (xs.filterMap id) ∧
      (layout = .required → h.definitionBytes = 0 ∧ h.numNulls = 0) := by
  obtain ⟨defs, flat, flag, hdr, body, level, mask, _⟩ := w.sections
  have total := counts (xs.map Option.isSome)
  rw [present] at total
  have n : (xs.filterMap id).length = (xs.map Option.isSome).length - (xs.map Option.isSome).count false := by
    omega
  rw [hdr]
  refine ⟨_, rfl, n, rfl, ?_, ?_, ?_⟩
  · rw [(lanes_wire _).1, n]
  · simp [body]
  · intro req
    subst layout
    have eq : flat = .required := Option.some.inj level.symm
    subst flat
    obtain ⟨empty, ones⟩ := mask
    exact ⟨by simp [empty], by rw [ones]; simp [List.count_replicate]⟩

public theorem decode_wire (physical : leaf.physicalType = some .float)
    (arity : leaf.numChildren.getD 0 = 0) (w : FrameSlots l layout s f xs) :
    xs.length = FlatColumn.pageSlots f.value ∧
    ∃ a, FlatColumn.pageParameters layout 0 f.value = some a ∧
      ByteStreamSplitPage.decode leaf .float a l (FlatColumn.frameBody s f) = .ok ⟨.floatBits, xs⟩ := by
  obtain ⟨a, params, _, prep⟩ := prepared w.sections
  obtain ⟨_, _, _, header, _, _, _, _, _, _, run, _⟩ := w.sections
  refine ⟨by simp [header, FlatColumn.pageSlots], a, params, ByteStreamSplitPage.decode_ok_iff.mpr ?_⟩
  have small : (xs.filterMap id).length < 2^31 :=
    Nat.lt_of_le_of_lt (List.length_filterMap_le id xs) (by simpa [Hybrid.runLimit] using run)
  refine ⟨_, xs.filterMap id, by simp [ByteStreamSplitPage.selectKind, physical, arity], prep, ?_, rfl, rfl⟩
  rw [present]
  exact decode_lanes _ w.width small w.values w.bytes

public theorem wrong_extent {mask : List Bool} {raw : List UInt8}
    (physical : leaf.physicalType = some .float) (arity : leaf.numChildren.getD 0 = 0)
    (parts : Sections l.page layout s f mask raw)
    (width : 4 ≤ l.scalars.width) (values : mask.count true ≤ l.scalars.values)
    (bytes : raw.length ≤ l.scalars.bytes) (wrong : raw.length ≠ 4 * mask.count true) :
    ∃ a, FlatColumn.pageParameters layout 0 f.value = some a ∧
      ByteStreamSplitPage.decode leaf .float a l (FlatColumn.frameBody s f) =
        .error (.scalar (if raw.length < 4 * mask.count true then .truncated else .trailingBytes)) := by
  obtain ⟨a, params, _, prep⟩ := prepared parts
  obtain ⟨_, _, _, _, _, _, _, _, _, _, run, _⟩ := parts
  have small : mask.count true < ByteStreamSplit.signedSizeLimit := by
    have := counts mask
    change mask.length < ByteStreamSplit.signedSizeLimit at run
    omega
  refine ⟨a, params, ?_⟩
  simp [ByteStreamSplitPage.decode, ByteStreamSplitPage.selectKind, physical, arity, prep,
    ByteStreamSplit.decode, ByteStreamSplit.Kind.width, ByteStreamSplit.decodeWords,
    show ¬ByteStreamSplit.signedSizeLimit ≤ 4 by decide, Nat.not_lt.mpr width, Nat.not_le.mpr small,
    Nat.not_lt.mpr values, Nat.not_lt.mpr bytes, wrong, bind, Except.bind, Except.mapError]
  by_cases h : raw.length < 4 * mask.count true <;> simp [h, Except.map]

public theorem unique {ys : List (Option UInt32)}
    (left : FrameSlots l layout s f xs) (right : FrameSlots l layout s f ys) : xs = ys := by
  let leaf : Footer.SchemaElement := ⟨some .float, none, some layout.repetition, "", none⟩
  obtain ⟨_, a, ha, da⟩ := decode_wire (leaf := leaf) rfl rfl left
  obtain ⟨_, b, hb, db⟩ := decode_wire (leaf := leaf) rfl rfl right
  cases Option.some.inj (ha.symm.trans hb)
  cases Except.ok.inj (da.symm.trans db)
  rfl

end Silmaril.Proofs.Formats.Parquet.ByteStreamSplitPage.V2Float
