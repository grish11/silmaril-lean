module

public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.RecordWriter.Defs
import Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.RecordWriter.Bytes
import Silmaril.Formats.Arrow.Writer.Thms

namespace Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.RecordWriter

open Silmaril.Formats Parquet.MapFile.V2Plain.ToArrow.Ipc.RecordWriter
open Feather.V1.FlatBuffers Feather.V2.Temporal
open Feather.V2.MapInt32 (Layout record)
open Feather.V1 (FBTable)
open Arrow.MetadataWriter.Wire (longs)

variable {s : KBytes} {d : Layout} {len x y w i : Nat} {t : FBTable}

private abbrev Test (base : Nat) (p : KBytes) (x w y : Nat) :=
  base ≤ x ∧ x - base + w ≤ p.len ∧ p.readLE (x - base) w = some y

private abbrev Constant (x w y : Nat) :=
  Test 0 head x w y ∨ Test 48 table x w y ∨ Test 80 links x w y ∨ Test 160 buffers x w y

private theorem fixed (b : Parts s d len) (ok : Constant x w y) : s.readLE x w = some y := by
  have one {pos p} (h : Reads s pos p) (a : Test pos p x w y) : s.readLE x w = some y := by
    simpa [Nat.add_sub_of_le a.1] using (h _ _ a.2.1).trans a.2.2
  rcases ok with a | a | a | a
  · exact one b.first a
  · exact one b.header a
  · exact one b.pointers a
  · exact one b.count a

private theorem jump (b : Parts s d len)
    (ok : Constant x 4 (y - x) ∧ x + 4 ≤ y ∧ y < 280) : UOffset s x y :=
  ⟨fixed b ok.1, ok.2.1, by omega, b.size.symm ▸ ok.2.2⟩

private theorem object (b : Parts s d len)
    (ok : (4 ≤ t.start ∧ t.start % 4 = 0) ∧ Constant t.start 4 (t.start - t.vtable) ∧
      (4 ≤ t.vtable ∧ t.vtable % 2 = 0) ∧ Constant t.vtable 2 (4 + 2 * t.slots) ∧
      t.vtable + (4 + 2 * t.slots) ≤ t.start ∧ Constant (t.vtable + 2) 2 (t.stop - t.start) ∧
      t.start + 4 ≤ t.stop ∧ t.stop ≤ 280) : TableAt s t := by
  obtain ⟨a, link, v, count, sep, size_, lo, hi⟩ := ok
  have := b.size
  refine ⟨a, ⟨_, fixed b link, by omega, ?_⟩, v, fixed b count, by omega,
    fixed b size_, ⟨lo, by omega⟩, .inl sep⟩
  unfold signedValue
  rw [ite_eq_left (by omega)]
  omega

private theorem slot (b : Parts s d len) (delta : Nat)
    (ok : i < t.slots ∧ Constant (t.vtable + 4 + i * 2) 2 delta ∧
      4 ≤ delta ∧ (t.start + delta) % w = 0 ∧ t.start + delta + w ≤ t.stop) :
    SlotAt s t i w (some (t.start + delta)) :=
  .present (.inr ⟨ok.1, fixed b ok.2.1⟩) ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2

private theorem scalar (h : SlotAt s t i w (some x)) (got : s.readLE x w = some y) :
    ScalarField s t i w y := by
  unfold KBytes.readLE at got
  split at got
  · exact Option.some.inj got ▸ .stored h
  · contradiction

private theorem long {xs : List Nat} (win : Reads s x (longs xs)) (at_ : xs[i]? = some y)
    (small : y < 2^63) : Metadata.LongAt s (x + 8 * i) y := by
  obtain ⟨hi, eq⟩ := List.getElem?_eq_some_iff.mp at_
  refine ⟨?_, small⟩
  rw [win _ _ (by simp only [longs, Arrow.Writer.emitWords_length]; omega),
    longs, Arrow.Writer.readLE_emitWords _ _ _ hi, eq, Nat.mod_eq_of_lt (by omega)]

private theorem pair_at {α : Type} {xs : List α} (a b : α → Nat) (hi : i < xs.length) :
    (pairs xs a b)[2 * i]? = some (a xs[i]) ∧ (pairs xs a b)[2 * i + 1]? = some (b xs[i]) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons t ts ih =>
    cases i with
    | zero => simp [pairs]
    | succ i =>
      simpa [pairs, Nat.mul_succ, Nat.add_assoc] using ih (i := i) (by simpa using hi)

private theorem structs {α : Type} {xs : List α} {a b : α → Nat}
    (win : Reads s x (longs (pairs xs a b))) (small : ∀ v ∈ xs, a v < 2^63 ∧ b v < 2^63) :
    List.Forall₂ (fun j v => Metadata.LongAt s (x + 16 * j) (a v) ∧ Metadata.LongAt s (x + 16 * j + 8) (b v))
      (List.range xs.length) xs := by
  refine List.forall₂_iff_get.mpr ⟨by simp, fun j _ hi => ?_⟩
  obtain ⟨left, right⟩ := pair_at a b hi
  obtain ⟨al, bl⟩ := small xs[j] (List.getElem_mem hi)
  have both := And.intro (long win left al) (long win right bl)
  simpa [show 8 * (2 * j) = 16 * j by omega, show 8 * (2 * j + 1) = 16 * j + 8 by omega, Nat.add_assoc] using both

private theorem absent (out : t.slots ≤ i) : FieldAbsent s t i := .absent (.inl ⟨out, rfl⟩)

private theorem empty (out : t.slots ≤ i) : Metadata.EmptyVector s t i w :=
  ⟨0, .absent (.absent (absent out))⟩

private def msg (b : Parts s d len) {l : Arrow.Limits} (ok : MetadataFits l d len) :
    Metadata.MessageAt l s 3 len :=
  ⟨⟨24, 48, 4, 4⟩, ⟨64, 88, 48, 3⟩,
    ⟨b.source, b.size.trans_le ok.metadata, jump b (by decide +kernel), object b (by decide +kernel),
      by decide, scalar (slot b 4 (by decide +kernel)) (fixed b (by decide +kernel)), empty (by decide)⟩,
    scalar (slot b 6 (by decide +kernel)) (fixed b (by decide +kernel)),
    .present (slot b 8 (by decide +kernel)) (jump b (by decide +kernel)), object b (by decide +kernel),
    scalar (slot b 16 (by decide +kernel)) (long b.body (i := 0) rfl ok.body).1, ok.body⟩

private theorem vector (b : Parts s d len) (pos count : Nat) (ref : RefField s t i (some pos))
    (ok : pos % 4 = 0 ∧ Constant pos 4 count ∧ pos + 4 + count * 16 ≤ 280 ∧ (pos + 4) % 8 = 0) :
    Metadata.VectorAt s t i 16 8 (pos + 4) count :=
  ⟨.present ref ok.1 (fixed b ok.2.1) (b.size.symm ▸ ok.2.2.1), .inr ok.2.2.2⟩

public theorem original {l : Arrow.Limits} (ok : MetadataFits l d len)
    (wf : s.wf = true) (bytes : s.toList = (metadata d len).toList) :
    ∃ h : Metadata.BatchAt l s (record d) len, h.nodeStart = 96 ∧ h.bufferStart = 168 ∧
      FieldAbsent s h.msg.root 4 ∧ FieldAbsent s h.msg.payload 4 := by
  let p := parts wf bytes
  have narrow := (ok.nodes d.parent (by simp [record])).1
  let t : FBTable := ⟨64, 88, 48, 3⟩
  have row : ScalarField s t 0 8 d.parent.length :=
    scalar (slot p 8 (by decide +kernel)) (long p.rows (i := 0) rfl narrow).1
  have nodes : Metadata.VectorAt s t 1 16 8 96 4 :=
    vector p 92 4 (.present (slot p 16 (by decide +kernel)) (jump p (by decide +kernel))) (by decide +kernel)
  have ds : Metadata.VectorAt s t 2 16 8 168 7 :=
    vector p 164 7 (.present (slot p 20 (by decide +kernel)) (jump p (by decide +kernel))) (by decide +kernel)
  have maxBuffers : 7 ≤ 3 * l.fields := by have := ok.fields; omega
  let h : Metadata.BatchAt l s (record d) len :=
    ⟨msg p ok, show 3 ≤ 5 by decide, row, narrow, ok.rows, 96, 168, nodes, ds, ok.fields, maxBuffers,
      absent (Nat.le_refl 3), empty (show 3 ≤ 4 by decide), structs p.nodes ok.nodes, structs p.regions ok.buffers⟩
  exact ⟨h, rfl, rfl, absent (Nat.le_refl 4), absent (show 3 ≤ 4 by decide)⟩

end Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.RecordWriter
