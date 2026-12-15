module

public import Silmaril.Formats.Feather.V2.Temporal.Time.Defs
import Batteries.Data.List.Lemmas

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.Time

open Silmaril.Formats.Arrow (Limits RecordBatch Buffer)
open Silmaril.Formats.Arrow.Body (validAt sliceBuffer)
open Silmaril.Formats.Feather.V2.Temporal.Time

variable {u : TimeUnit} {bitmap data : KBytes}

public theorem slot_iff {i : Nat} {x : Option Int} :
    readSlot u bitmap data i = .ok x ↔ Slot u bitmap data i x ∧ ∀ t, x = some t → InDay u t := by
  unfold readSlot Slot
  cases validAt bitmap i with
  | none => simp
  | some v =>
    cases data.readLE (byteWidth u * i) (byteWidth u) with
    | none => simp
    | some word =>
      cases v
      · simp [pure, Except.pure]; grind
      · by_cases h : InDay u (signed u word) <;> simp [h, pure, Except.pure] <;> grind

private theorem slots {is : List Nat} {xs : Counts} :
    is.mapM (readSlot u bitmap data) = .ok xs ↔
      List.Forall₂ (Slot u bitmap data) is xs ∧ Valid u xs := by
  rw [List.mapM_eq_ok_iff_forall₂]
  induction is generalizing xs with
  | nil => cases xs <;> simp [Valid]
  | cons i is ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      rw [List.forall₂_cons, List.forall₂_cons, slot_iff, ih]
      simp only [Valid, List.mem_cons]
      grind

variable {limits : Limits} {batch : RecordBatch} {body : KBytes} {xs : Counts}

private theorem complete {bm buf : Buffer} (w : BodyAt limits body u xs bm buf) (v : Valid u xs) :
    readBody limits u (record xs bm buf) body = .ok xs := by
  have reads := slots.mpr ⟨w.slots, v⟩
  have bits : ¬ (bm.length ≠ 0 ∧ 8 * bm.length < xs.length) := by have := w.bits; omega
  simp [readBody, record, Nat.not_lt.mpr w.size, Nat.not_lt.mpr w.rows, w.source, w.aligned,
    w.ordered, bits, Nat.not_lt.mpr w.words, reads, bind, Except.bind, pure, Except.pure]

private theorem guarded {p : Prop} [Decidable p] {err : Error} {rest : Except Error Counts}
    (h : (if p then .error err else rest) = .ok xs) : ¬ p ∧ rest = .ok xs := by
  split at h <;> first | contradiction | exact ⟨by assumption, h⟩

public theorem body_iff :
    readBody limits u batch body = .ok xs ↔
      ∃ bm buf, batch = record xs bm buf ∧ BodyAt limits body u xs bm buf ∧ Valid u xs := by
  refine ⟨fun h => ?_, fun ⟨bm, buf, eq, w, v⟩ => eq.symm ▸ complete w v⟩
  unfold readBody at h
  obtain ⟨size, h⟩ := guarded h
  obtain ⟨rows, h⟩ := guarded h
  obtain ⟨wf, h⟩ := guarded h
  obtain ⟨align, h⟩ := guarded h
  split at h <;> try contradiction
  rename_i node ns
  split at h <;> try contradiction
  rename_i bm buf bs
  obtain ⟨layout, h⟩ := guarded h
  obtain ⟨bitmapSize, h⟩ := guarded h
  obtain ⟨words, h⟩ := guarded h
  cases read : (List.range node.length).mapM (readSlot u (sliceBuffer body bm) (sliceBuffer body buf)) with
  | error err => simp [read, bind, Except.bind] at h
  | ok ys =>
    simp only [read, bind, Except.bind] at h
    split at h <;> try contradiction
    rename_i count
    cases Except.ok.inj h
    obtain ⟨wire, v⟩ := slots.mp read
    have len : node.length = xs.length := by simpa using wire.length_eq
    rw [len] at wire
    have shape := not_or.mp layout
    have eq : batch = record xs bm buf := by
      have n := (not_not.mp shape.1).symm.trans len
      have c := not_not.mp count
      cases batch; cases node
      dsimp only at n ns bs c len
      rw [n, ns, bs, len, ← c]
      rfl
    exact ⟨bm, buf, eq, ⟨by omega, by simpa using wf, not_not.mp align, by omega,
      not_not.mp shape.2, by omega, len ▸ Nat.le_of_not_gt words, wire⟩, v⟩

end Silmaril.Proofs.Formats.Feather.V2.Temporal.Time
