module

public import Silmaril.Formats.Parquet.DeltaPage.V2Bytes.Defs
import Silmaril.Formats.Parquet.DeltaByteArray.Wire.Thms
import Silmaril.Formats.Parquet.DeltaPage.Thms
import Silmaril.Formats.Parquet.ScalarPage.Thms
import Silmaril.Formats.Parquet.FlatPage.Thms
import Silmaril.Formats.Parquet.Payload.Uncompressed.Thms

namespace Silmaril.Proofs.Formats.Parquet.DeltaPage.V2Bytes

open Silmaril.Formats Silmaril.Formats.Parquet
open DeltaPage.V2Bytes

variable {layout : FlatColumn.Layout} {s : Bytes} {f : Page.Frame}

private theorem counts (xs : List Bool) : xs.count true + xs.count false = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp_all <;> omega

public theorem prepared {l : ScalarPage.Limits} {mask : List Bool} {raw : List UInt8}
    (w : Sections l layout s f mask raw) :
    ∃ a, FlatColumn.pageParameters layout 0 f.value = some a ∧ a.encoding = 7 ∧
      ScalarPage.prepareFor 7 a l (FlatColumn.frameBody s f) = .ok ⟨mask, .ofList raw⟩ := by
  obtain ⟨defs, flat, flag, header, split, schema, levels, small, stored, expanded, run, slots, cap⟩ := w
  let size := defs.length + raw.length
  let a : ScalarPage.Parameters :=
    ⟨⟨size, size⟩, layout.levels, mask.length, 0, 7,
      .v2 (mask.count false) mask.length 0 defs.length (some flag)⟩
  refine ⟨a, by rw [header]; rfl, rfl, ?_⟩
  have extent : (FlatColumn.frameBody s f).length = size := by
    rw [← Bytes.length_toList, split, List.length_append, Bytes.length_toList]
  have valid : ScalarPage.validateFor 7 a l (FlatColumn.frameBody s f) = .ok flat := by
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

variable {l : DeltaPage.Limits} {xs : List (Option Bytes)}

public theorem decode_wire (w : FrameSlots l layout s f xs) :
    xs.length = FlatColumn.pageSlots f.value ∧
    ∃ a, FlatColumn.pageParameters layout 0 f.value = some a ∧
      DeltaPage.decode .byteArray a l (FlatColumn.frameBody s f) = .ok xs := by
  obtain ⟨raw, sections, wire⟩ := w
  obtain ⟨a, params, tag, prep⟩ := prepared sections
  obtain ⟨_, _, _, header, _⟩ := sections
  refine ⟨by simp [header, FlatColumn.pageSlots], a, params, DeltaPage.decode_ok_iff.mpr ?_⟩
  have count := FlatPage.reconstruct_exists_iff (xs.map Option.isSome) (xs.filterMap id)
  have present := count.mp ⟨xs, FlatPage.reconstruct_ok_iff.mpr ⟨rfl, rfl⟩⟩
  have scalar : DeltaByteArray.decode l.byteArray (xs.filterMap id).length (.ofList raw) = .ok (xs.filterMap id) :=
    DeltaByteArray.decode_iff.mpr (by simpa using wire)
  refine ⟨.byteArray, _, _, tag, prep, ?_, rfl, rfl⟩
  simp [DeltaPage.Encoding.read, present, scalar, Except.mapError]

end Silmaril.Proofs.Formats.Parquet.DeltaPage.V2Bytes
