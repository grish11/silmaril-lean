module

public import Silmaril.Formats.Parquet.MapPage.V2Plain.Wire
import Silmaril.Formats.Parquet.ListPage.V2Plain.Thms
import Silmaril.Formats.Parquet.Hybrid.Thms
import Silmaril.Formats.Parquet.Plain.Thms
import Silmaril.Formats.Parquet.FlatPage.Thms
import Silmaril.Prelude.Bytes.Digits.Thms

namespace Silmaril.Proofs.Formats.Parquet.MapPage.V2Plain

open Silmaril.Formats Parquet MapPage.V2Plain
open ListPage (Event rowEvents)
open ListPage.V2Plain (repetitions present assemble reconstruct_iff)

private theorem slot (e : Event) (first : e ≠ .first none) (next : e ≠ .next none) :
    keySlot (e.wire.1, keyDefinition e, e.wire.2.2) = .ok e ∧
      e.wire.2.2.isSome = (keyDefinition e == 2) := by
  cases e with
  | nullList | emptyList => exact ⟨rfl, rfl⟩
  | first x | next x =>
    cases x with
    | none => contradiction
    | some _ => exact ⟨rfl, rfl⟩

private theorem all (es : List Event) (required : .first none ∉ es ∧ .next none ∉ es) :
    ((repetitions es).zip ((es.map keyDefinition).zip (es.map (·.wire.2.2)))).mapM keySlot = .ok es ∧
      (es.map (·.wire.2.2)).map Option.isSome = (es.map keyDefinition).map (· == 2) ∧
      (es.map keyDefinition).any (· > 2) = false := by
  induction es with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons e es ih =>
    simp only [List.mem_cons, not_or] at required
    obtain ⟨read, mask⟩ := slot e (Ne.symm required.1.1) (Ne.symm required.2.1)
    obtain ⟨reads, masks, range⟩ := ih ⟨required.1.2, required.2.2⟩
    refine ⟨?_, by simp only [List.map_cons, mask, masks], ?_⟩
    · change ((e.wire.1, keyDefinition e, e.wire.2.2) ::
        (repetitions es).zip ((es.map keyDefinition).zip (es.map (·.wire.2.2)))).mapM keySlot = _
      rw [List.mapM_cons, read]
      simp only [bind, Except.bind, reads]
      rfl
    · simp only [List.map_cons, List.any_cons, range]
      cases e <;> rfl

public theorem sections {l : Hybrid.Limits} {r d s : Bytes} {es : List Event}
    (w : KeySections l r d s es) : keySections l es.length r d s = .ok es := by
  have rep := Hybrid.decode_ok_iff.mpr ⟨by decide, w.count, w.slots, w.repCap, w.reps⟩
  have defn := Hybrid.decode_ok_iff.mpr ⟨by decide, w.count, w.slots, w.defCap, w.defs⟩
  obtain ⟨read, mask, range⟩ := all es w.required
  have fill : FlatPage.reconstruct ((es.map keyDefinition).map (· == 2)) (present es) = .ok (es.map (·.wire.2.2)) :=
    FlatPage.reconstruct_ok_iff.mpr ⟨mask, by simp [present, List.filterMap_map]⟩
  have count := (FlatPage.reconstruct_exists_iff _ _).mp ⟨_, fill⟩
  simp only [keySections, rep, defn, range, Bool.false_eq_true, ↓reduceIte, count, w.plain,
    Plain.decodeInt32_encodeInt32, fill, read, Except.mapError, bind, Except.bind]

public theorem high_definition {l : Hybrid.Limits} {r d s : Bytes} {n : Nat} {rs ds : List Nat}
    (count : n < Hybrid.runLimit) (slots : n ≤ l.values) (rep : r.length ≤ l.bytes)
    (defn : d.length ≤ l.bytes) (rw_ : Hybrid.Wire 1 n r.toList rs)
    (dw : Hybrid.Wire 2 n d.toList ds) (bad : 3 ∈ ds) :
    keySections l n r d s = .error .levelPair := by
  have high : ds.any (· > 2) = true := List.any_eq_true.mpr ⟨3, bad, by decide⟩
  have hr := Hybrid.decode_ok_iff.mpr ⟨by decide, count, slots, rep, rw_⟩
  have hd := Hybrid.decode_ok_iff.mpr ⟨by decide, count, slots, defn, dw⟩
  simp [keySections, hr, hd, high, Except.mapError, bind, Except.bind]
  rfl

variable {l : ListPage.Limits} {i : Page.DataV2} {body : Bytes} {rs : List ListPage.Row}

private theorem word_size (xs : List Int32) : (Plain.encodeInt32 xs).length = 4 * xs.length := by
  simp only [Plain.encodeInt32, Plain.encodeWords, Bytes.length_ofList]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, ih, Plain.writeUInt32Word, KBytes.length_unpack]
    simp [Nat.mul_add, Nat.add_comm]

public theorem body_size {side : Side} (w : Body side l i body rs) :
    body.length = i.repetitionBytes + i.definitionBytes + 4 * (i.numValues - i.numNulls) := by
  cases side with
  | value => exact ListPage.V2Plain.body_size w
  | key =>
    obtain ⟨r, d, s, hr, hd, split, levels⟩ := w.sections
    have count := w.nullCount
    rw [← Bytes.length_toList, split, List.length_append, List.length_append,
      Bytes.length_toList, Bytes.length_toList, Bytes.length_toList, hr, hd, levels.plain, word_size]
    omega

public theorem decode (w : KeyBody l i body rs) : decodeKeys l i body = .ok (rs.flatMap rowEvents, rs) := by
  obtain ⟨r, d, s, hr, hd, split, levels⟩ := w.sections
  have size : i.repetitionBytes + i.definitionBytes ≤ body.length := by
    rw [body_size (side := .key) w]
    omega
  have read := sections levels
  rw [w.slotCount] at read
  have done : assemble i (rs.flatMap rowEvents) = .ok rs := by
    rw [assemble, reconstruct_iff.mpr rfl]
    simp [w.rowCount, w.nullCount, Except.mapError, bind, Except.bind, pure, Except.pure]
  simp only [decodeKeys, Nat.not_lt.mpr w.rowCap, Nat.not_lt.mpr size, ↓reduceIte]
  simp only [split, List.append_assoc, ← hr, ← hd, ← Bytes.length_toList, List.take_left, List.drop_left,
    Bytes.ofList_toList, read, done, Except.mapError, bind, Except.bind, pure, Except.pure]

end Silmaril.Proofs.Formats.Parquet.MapPage.V2Plain
