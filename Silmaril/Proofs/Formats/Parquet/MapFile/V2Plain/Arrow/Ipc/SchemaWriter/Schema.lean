module

public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.SchemaWriter.Defs
public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.Wire
import Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.SchemaWriter.Bytes
import Silmaril.Prelude.Bytes.Thms

namespace Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.SchemaWriter

open Silmaril.Formats Parquet.MapFile.V2Plain.ToArrow.Ipc Parquet.MapFile.V2Plain.ToArrow.Ipc.SchemaWriter
open Feather.V1.FlatBuffers Feather.V2 Feather.V2.Temporal
open Feather.V1 (FBTable)

private structure Base (s : KBytes) : Prop where
  head : Piece s 0 fixed
  beyond : 312 < s.len

variable {s : KBytes} {t : FBTable} {j w x y : Nat}

private theorem atWord (b : Base s) (test : x + w ≤ 312 ∧ fixed.readLE x w = some y) :
    s.readLE x w = some y := by
  simpa using (word b.head (fixed_size.symm ▸ test.1)).trans test.2

private theorem jump (b : Base s)
    (ok : (x + 4 ≤ 312 ∧ fixed.readLE x 4 = some (y - x)) ∧ x + 4 ≤ y ∧ y ≤ 312) :
    UOffset s x y :=
  ⟨atWord b ok.1, ok.2.1, by omega, Nat.lt_of_le_of_lt ok.2.2 b.beyond⟩

/-- All vtables precede their objects. Check the actual signed displacement. -/
private theorem table (b : Base s)
    (test : (4 ≤ t.start ∧ t.start % 4 = 0) ∧
      fixed.readLE t.start 4 = some (t.start - t.vtable) ∧
      (4 ≤ t.vtable ∧ t.vtable % 2 = 0) ∧ fixed.readLE t.vtable 2 = some (4 + 2 * t.slots) ∧
      t.vtable + (4 + 2 * t.slots) ≤ t.start ∧ fixed.readLE (t.vtable + 2) 2 = some (t.stop - t.start) ∧
      t.start + 4 ≤ t.stop ∧ t.stop ≤ 312) : TableAt s t := by
  obtain ⟨a, link, v, len_, sep, obj, lo, hi⟩ := test
  have := b.beyond
  refine ⟨a, ⟨_, atWord b ⟨by omega, link⟩, by omega, ?_⟩, v, atWord b ⟨by omega, len_⟩,
    by omega, atWord b ⟨by omega, obj⟩, ⟨lo, by omega⟩, .inl sep⟩
  unfold signedValue
  rw [ite_eq_left (by omega)]
  omega

private theorem absent (b : Base s)
    (ok : t.slots ≤ j ∨ (j < t.slots ∧ t.vtable + 4 + j * 2 + 2 ≤ 312 ∧
      fixed.readLE (t.vtable + 4 + j * 2) 2 = some 0)) : SlotAt s t j w none := by
  rcases ok with out | ⟨lt, pair⟩
  · exact .absent (.inl ⟨out, rfl⟩)
  · exact .absent (.inr ⟨lt, atWord b pair⟩)

private theorem stored (b : Base s) (delta : Nat)
    (ok : j < t.slots ∧ (t.vtable + 4 + j * 2 + 2 ≤ 312 ∧
      fixed.readLE (t.vtable + 4 + j * 2) 2 = some delta) ∧
      4 ≤ delta ∧ (t.start + delta) % w = 0 ∧ t.start + delta + w ≤ t.stop) :
    SlotAt s t j w (some (t.start + delta)) :=
  .present (.inr ⟨ok.1, atWord b ok.2.1⟩) ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2

private theorem scalar (b : Base s) (delta : Nat)
    (h : SlotAt s t j w (some (t.start + delta)))
    (ok : t.start + delta + w ≤ 312 ∧ fixed.readLE (t.start + delta) w = some y) :
    ScalarField s t j w y := by
  have got := atWord b ok
  have := b.beyond
  simp only [KBytes.readLE, show t.start + delta + w ≤ s.len by omega, ↓reduceIte, Option.some.injEq] at got
  exact got ▸ .stored h

private theorem empty (h : SlotAt s t j 4 none) : Metadata.EmptyVector s t j w :=
  ⟨0, .absent (.absent h)⟩

private theorem vector (b : Base s) (x : Nat) {n : Nat} (ref : RefField s t j (some x))
    (ok : x % 4 = 0 ∧ (x + 4 ≤ 312 ∧ fixed.readLE x 4 = some n) ∧ x + 4 + n * 4 ≤ 312) :
    Metadata.VectorAt s t j 4 4 (x + 4) n :=
  ⟨.present ref ok.1 (atWord b ok.2.1) (Nat.le_trans ok.2.2 b.beyond.le), .inr (by omega)⟩

private theorem text (b : Base s) (x : Nat) {label : String} (ref : RefField s t 0 (some x))
    (ok : x % 4 = 0 ∧ fixed.readLE x 4 = some label.utf8ByteSize ∧ x + 4 + label.utf8ByteSize < 312 ∧
      fixed.readLE (x + 4 + label.utf8ByteSize) 1 = some 0 ∧
      (fixed.slice (x + 4) label.utf8ByteSize).toByteArray = label.toByteArray) :
    Metadata.TextAt s t 0 (some label) := by
  obtain ⟨align, count_, inside, nul, bytes⟩ := ok
  refine .present label ref align (atWord b ⟨by omega, count_⟩) (Nat.lt_trans inside b.beyond)
    (atWord b ⟨by omega, nul⟩) ?_
  simpa using (octets b.head (off := x + 4) (w := label.utf8ByteSize) (by rw [fixed_size]; omega)).trans bytes

private def message (b : Base s) (l : Arrow.Limits) (cap : s.len ≤ l.metadataBytes) :
    Metadata.MessageAt l s 1 0 :=
  ⟨⟨24, 48, 4, 4⟩, ⟨56, 64, 48, 2⟩,
    ⟨b.head.source, cap, jump b (by decide +kernel), table b (by decide +kernel), by decide,
      scalar b 4 (stored b 4 (by decide +kernel)) (by decide +kernel), empty (absent b (by decide))⟩,
    scalar b 6 (stored b 6 (by decide +kernel)) (by decide +kernel),
    .present (stored b 8 (by decide +kernel)) (jump b (by decide +kernel)), table b (by decide +kernel),
    scalar b 16 (stored b 16 (by decide +kernel)) (by decide +kernel), by decide⟩

private def parent (b : Base s) (name : String) (p : Piece s 0 (metadata name)) (small : name.utf8ByteSize < 2^31) :
    MapInt32.BranchAt s 68 17 true 1 name :=
  let h := nameBytes p small
  ⟨⟨88, 108, 72, 6⟩, ⟨112, 116, 108, 0⟩, some name,
    jump b (by decide +kernel), table b (by decide +kernel), by decide,
    .present (pos := 312) name (.present (stored b 4 (by decide +kernel)) (jump b (by decide +kernel)))
      rfl h.1 h.2.1 h.2.2.1 h.2.2.2, rfl,
    scalar b 8 (stored b 8 (by decide +kernel)) (by decide +kernel),
    scalar b 9 (stored b 9 (by decide +kernel)) (by decide +kernel),
    .present (stored b 12 (by decide +kernel)) (jump b (by decide +kernel)), table b (by decide +kernel),
    absent b (by decide +kernel), 120,
    vector b 116 (.present (stored b 16 (by decide +kernel)) (jump b (by decide +kernel))) (by decide +kernel),
    empty (absent b (by decide))⟩

private def entries (b : Base s) : MapInt32.BranchAt s 120 13 false 2 "entries" :=
  ⟨⟨140, 160, 124, 6⟩, ⟨164, 168, 160, 0⟩, some "entries",
    jump b (by decide +kernel), table b (by decide +kernel), by decide,
    text b 180 (.present (stored b 4 (by decide +kernel)) (jump b (by decide +kernel))) (by decide +kernel), rfl,
    scalar b 8 (stored b 8 (by decide +kernel)) (by decide +kernel),
    scalar b 9 (stored b 9 (by decide +kernel)) (by decide +kernel),
    .present (stored b 12 (by decide +kernel)) (jump b (by decide +kernel)), table b (by decide +kernel),
    absent b (by decide +kernel), 172,
    vector b 168 (.present (stored b 16 (by decide +kernel)) (jump b (by decide +kernel))) (by decide +kernel),
    empty (absent b (by decide))⟩

private def key (b : Base s) : Metadata.FieldAt s 172 ⟨"key", false, .primitive .int32⟩ :=
  ⟨⟨204, 220, 192, 4⟩, ⟨228, 240, 220, 2⟩, 2, some "key",
    jump b (by decide +kernel), table b (by decide +kernel), by decide,
    text b 240 (.present (stored b 4 (by decide +kernel)) (jump b (by decide +kernel))) (by decide +kernel), rfl,
    scalar b 8 (stored b 8 (by decide +kernel)) (by decide +kernel),
    scalar b 9 (stored b 9 (by decide +kernel)) (by decide +kernel),
    .present (stored b 12 (by decide +kernel)) (jump b (by decide +kernel)), table b (by decide +kernel),
    .int32 (by decide)
      (scalar b 4 (stored b 4 (by decide +kernel)) (by decide +kernel))
      (scalar b 8 (stored b 8 (by decide +kernel)) (by decide +kernel)),
    absent b (by decide), empty (absent b (by decide)), empty (absent b (by decide))⟩

private def value (b : Base s) : Metadata.FieldAt s 176 ⟨"value", true, .primitive .int32⟩ :=
  ⟨⟨260, 276, 248, 4⟩, ⟨284, 296, 276, 2⟩, 2, some "value",
    jump b (by decide +kernel), table b (by decide +kernel), by decide,
    text b 296 (.present (stored b 4 (by decide +kernel)) (jump b (by decide +kernel))) (by decide +kernel), rfl,
    scalar b 8 (stored b 8 (by decide +kernel)) (by decide +kernel),
    scalar b 9 (stored b 9 (by decide +kernel)) (by decide +kernel),
    .present (stored b 12 (by decide +kernel)) (jump b (by decide +kernel)), table b (by decide +kernel),
    .int32 (by decide)
      (scalar b 4 (stored b 4 (by decide +kernel)) (by decide +kernel))
      (scalar b 8 (stored b 8 (by decide +kernel)) (by decide +kernel)),
    absent b (by decide), empty (absent b (by decide)), empty (absent b (by decide))⟩

/-- The schema witness is independent of the byte tree shape. -/
public theorem schema {l : Caps} {name : String} {tail : Nat} (fits : Fits l name.utf8ByteSize tail)
    (wf : s.wf = true) (bytes : s.toList = (metadata name).toList) :
    MapInt32.SchemaBytes l.record.ipc s (field name) := by
  have equal : s.len = (metadata name).len := by
    rw [← KBytes.length_toList s wf, bytes, KBytes.length_toList _ (extent name).1]
  have len_ := equal.trans (extent name).2
  have p : Piece s 0 (metadata name) := ⟨wf, (extent name).1, by omega, [], by simpa using bytes⟩
  let b : Base s := ⟨fixedPart p, by unfold size at len_; omega⟩
  have bound := fits.2.1
  have small : name.utf8ByteSize < 2^31 := by unfold size at bound; omega
  let msg := message b l.record.ipc (len_.trans_le fits.2.2.1)
  refine ⟨msg, ⟨?_⟩⟩
  change MapInt32.SchemaAt _ _ ⟨56, 64, 48, 2⟩ _
  refine ⟨68, by decide, .default (absent b (by decide +kernel)),
    vector b 64 (.present (stored b 4 (by decide +kernel)) (jump b (by decide +kernel))) (by decide +kernel),
    Nat.le_trans (by decide : 1 ≤ 4) fits.2.2.2.1, empty (absent b (by decide)), empty (absent b (by decide)),
    ⟨parent b name p small, ?_, ?_, entries b, ?_, key b, value b⟩⟩
  · exact Nat.zero_le _
  · exact .default (.absent (.inl ⟨Nat.le_refl 0, rfl⟩))
  · exact Nat.le_refl 0

end Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.SchemaWriter
