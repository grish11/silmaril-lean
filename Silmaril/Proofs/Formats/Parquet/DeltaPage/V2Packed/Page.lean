module

public import Silmaril.Formats.Parquet.DeltaPage.V2Packed.Defs
import Silmaril.Formats.Parquet.DeltaBinaryPacked.Complete.Thms
import Silmaril.Formats.Parquet.DeltaPage.Thms
import Silmaril.Formats.Parquet.ScalarPage.Thms
import Silmaril.Formats.Parquet.FlatPage.Thms
import Silmaril.Formats.Parquet.Payload.Uncompressed.Thms

namespace Silmaril.Proofs.Formats.Parquet.DeltaPage.V2Packed

open Silmaril.Formats Silmaril.Formats.Parquet
open DeltaPage.V2Packed

variable {layout : FlatColumn.Layout} {s : Bytes} {f : Page.Frame}

private theorem counts (xs : List Bool) : xs.count true + xs.count false = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp_all <;> omega

public theorem prepared {l : ScalarPage.Limits} {mask : List Bool} {raw : List UInt8}
    (w : Sections l layout s f mask raw) :
    ∃ a, FlatColumn.pageParameters layout 0 f.value = some a ∧ a.encoding = 5 ∧
      ScalarPage.prepareFor 5 a l (FlatColumn.frameBody s f) = .ok ⟨mask, .ofList raw⟩ := by
  obtain ⟨defs, flat, flag, header, split, schema, levels, small, stored, expanded, run, slots, cap⟩ := w
  let size := defs.length + raw.length
  let a : ScalarPage.Parameters :=
    ⟨⟨size, size⟩, layout.levels, mask.length, 0, 5,
      .v2 (mask.count false) mask.length 0 defs.length (some flag)⟩
  refine ⟨a, by rw [header]; rfl, rfl, ?_⟩
  have extent : (FlatColumn.frameBody s f).length = size := by
    rw [← Bytes.length_toList, split, List.length_append, Bytes.length_toList]
  have valid : ScalarPage.validateFor 5 a l (FlatColumn.frameBody s f) = .ok flat := by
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

variable {p : DeltaBinaryPacked.Physical} {l : DeltaPage.Limits} {xs : List (Option p.Value)}

public theorem decode_wire (w : FrameSlots p l layout s f xs) :
    xs.length = FlatColumn.pageSlots f.value ∧
    ∃ a, FlatColumn.pageParameters layout 0 f.value = some a ∧
      DeltaPage.decode (.signed p) a l (FlatColumn.frameBody s f) = .ok xs := by
  obtain ⟨x, sections, size, valid, values⟩ := w
  obtain ⟨a, params, tag, prep⟩ := prepared sections
  obtain ⟨_, _, _, header, _⟩ := sections
  refine ⟨by simp [header, FlatColumn.pageSlots], a, params, DeltaPage.decode_ok_iff.mpr ?_⟩
  have count := FlatPage.reconstruct_exists_iff (xs.map Option.isSome) (xs.filterMap id)
  have present := count.mp ⟨xs, FlatPage.reconstruct_ok_iff.mpr ⟨rfl, rfl⟩⟩
  have scalar := DeltaBinaryPacked.decode_complete (s := .ofList x.wire) (by simpa using size)
    (Bytes.toList_ofList _) valid
  refine ⟨.binaryPacked p, _, _, tag, prep, ?_, rfl, values⟩
  simp [DeltaPage.Encoding.read, present, scalar, Except.mapError]

end Silmaril.Proofs.Formats.Parquet.DeltaPage.V2Packed
