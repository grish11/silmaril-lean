module

public import Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.BodyWriter.Packing
public import Silmaril.Formats.Feather.V2.MapInt32.Defs
import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Writer.Thms
import Silmaril.Formats.Arrow.Writer.Thms

namespace Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.BodyWriter

open Silmaril.Formats Parquet.MapFile.V2Plain.ToArrow.Ipc.BodyWriter Feather.V2.MapInt32
open Arrow.Body (sliceBuffer validAt)
open Arrow.Writer (emitWords emitBitmap)

variable {rs : List Row} {s : KBytes} {i : Nat}

private theorem split (rs : List Row) (i : Nat) :
    entries rs = entries (rs.take i) ++ entries (rs.drop i) := by
  simp only [entries, ← List.flatMap_append, List.take_append_drop]

public theorem endpoint_le (rs : List Row) (i : Nat) : endpoint rs i ≤ (entries rs).length := by
  rw [split rs i, List.length_append]
  exact Nat.le_add_right _ _

public theorem segment (hi : i < rs.length) :
    endpoint rs (i + 1) = endpoint rs i + (rs[i].getD []).length ∧
    (entries rs).extract (endpoint rs i) (endpoint rs (i + 1)) = rs[i].getD [] := by
  have next : endpoint rs (i + 1) = endpoint rs i + (rs[i].getD []).length := by
    simp only [endpoint, List.take_succ_eq_append_getElem hi, entries, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
  refine ⟨next, ?_⟩
  have rest : entries (rs.drop i) = rs[i].getD [] ++ entries (rs.drop (i + 1)) :=
    (congrArg entries (List.drop_eq_getElem_cons hi)).trans (by unfold entries; rw [List.flatMap_cons])
  rw [split rs i, rest, next]
  simp [List.extract, endpoint]

private theorem endpoints (hi : i ≤ rs.length) :
    (offsets rs)[i]? = some (endpoint rs i) := by
  unfold offsets
  rw [Arrow.RecursiveSchema.Batch.Writer.offset_at _ (by simpa)]
  simp [endpoint, entries, List.length_flatMap, List.map_take]

public theorem offset (h : Same s (body rs)) (small : (entries rs).length < 2^31)
    (hi : i ≤ rs.length) :
    (sliceBuffer s (layout rs).offsets).readLE (4 * i) 4 = some (endpoint rs i) ∧ endpoint rs i < 2^31 := by
  have w := (regions h).2
  simp only [Layout.buffers, pieces, List.forall₂_cons] at w
  obtain ⟨_, off, _⟩ := w
  obtain ⟨idx, eq⟩ := List.getElem?_eq_some_iff.mp (endpoints hi)
  have fits := Nat.lt_of_le_of_lt (endpoint_le rs i) small
  rw [off.word, Arrow.Writer.readLE_emitWords _ _ _ idx, eq, Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl, fits⟩

public theorem parent_bit (h : Same s (body rs)) (hi : i < rs.length) :
    validAt (sliceBuffer s (layout rs).parentBits) i = some rs[i].isSome := by
  have w := (regions h).2
  simp only [Layout.buffers, pieces, List.forall₂_cons] at w
  rw [w.1.bit, Arrow.Writer.emitBitmap_valid _ _ hi]

public theorem parent (h : Same s (body rs)) (small : (entries rs).length < 2^31)
    (hi : i < rs.length) :
    Slot (sliceBuffer s (layout rs).parentBits) (sliceBuffer s (layout rs).offsets)
      (entries rs) i rs[i] := by
  have lo := offset h small hi.le
  have end_ := offset h small (show i + 1 ≤ rs.length by omega)
  obtain ⟨step, xs⟩ := segment hi
  refine ⟨rs[i].isSome, endpoint rs i, endpoint rs (i + 1), parent_bit h hi, lo.1, end_.1,
    by omega, end_.2, endpoint_le rs _, ?_⟩
  rw [xs]
  cases rs[i] <;> rfl

private theorem word {xs : List Entry} (f : Entry → Nat) (hi : i < xs.length)
    (narrow : f xs[i] < 256^4) (h : Same s (emitWords 4 (xs.map f))) :
    s.readLE (4 * i) 4 = some (f xs[i]) := by
  rw [h.word, Arrow.Writer.readLE_emitWords _ _ _ (by simpa), List.getElem_map, Nat.mod_eq_of_lt narrow]

public theorem words (h : Same s (body rs)) (hi : i < (entries rs).length) :
    let x := (entries rs)[i]
    let l := layout rs
    validAt (sliceBuffer s l.entryBits) i = some true ∧ validAt (sliceBuffer s l.keyBits) i = some true ∧
    (sliceBuffer s l.keyData).readLE (4 * i) 4 = some (keyWord x) ∧
    validAt (sliceBuffer s l.valueBits) i = some x.2.isSome ∧
    (sliceBuffer s l.valueData).readLE (4 * i) 4 = some (valueWord x) := by
  have w := (regions h).2
  simp only [Layout.buffers, pieces, List.forall₂_cons] at w
  obtain ⟨_, _, eb, kb, kd, vb, vd, _⟩ := w
  refine ⟨(eb.bit i).trans rfl, (kb.bit i).trans rfl,
    word keyWord hi (entries rs)[i].1.toUInt32.toNat_lt kd, ?_,
    word valueWord hi ((entries rs)[i].2.getD 0).toUInt32.toNat_lt vd⟩
  rw [vb.bit, Arrow.Writer.emitBitmap_valid _ _ (by simpa), List.getElem_map]

public theorem entry (h : Same s (body rs)) (hi : i < (entries rs).length) :
    EntryAt (sliceBuffer s (layout rs).entryBits) ((layout rs).keys s) ((layout rs).values s)
      i (entries rs)[i] := by
  obtain ⟨eb, kb, kd, vb, vd⟩ := words h hi
  refine ⟨eb, ⟨true, kb, _, kd, ?_⟩, ⟨_, vb, _, vd, ?_⟩⟩
  · simp [keyWord, ← UInt32.toInt32_ofNat']
  · cases eq : (entries rs)[i].2 <;> simp [valueWord, eq, ← UInt32.toInt32_ofNat']

end Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.BodyWriter
