module

public import Silmaril.Formats.Feather.V2.Temporal.Duration.Defs
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Duration.Inversion
import Silmaril.Formats.Feather.V2.Temporal.Inversion.Thms
import Batteries.Data.List.Lemmas

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.Duration

open Silmaril.Formats
open Silmaril.Formats.Feather.V2.Temporal.Duration
open Silmaril.Formats.Feather.V2.Temporal.Date64 (Slot record)
open Silmaril.Formats.Feather.V2.Temporal.Inversion (record_iff)
open Arrow.Body (validAt sliceBuffer)

variable {bitmap data : KBytes} {xs : Counts}

public theorem slot_iff {i : Nat} {x : Option Int64} :
    readSlot bitmap data i = .ok x ↔ Slot bitmap data i x := by
  unfold readSlot Slot
  cases validAt bitmap i <;> cases data.readLE (8 * i) 8 <;> simp [pure, Except.pure, eq_comm]

private theorem slots {is : List Nat} :
    is.mapM (readSlot bitmap data) = .ok xs ↔ List.Forall₂ (Slot bitmap data) is xs := by
  rw [List.mapM_eq_ok_iff_forall₂]
  simp only [slot_iff]

variable {ipc : Arrow.Limits} {batch : Arrow.RecordBatch} {msg body : KBytes}

public theorem read_body (w : RecordAt ipc msg body xs) :
    readBody ipc (record xs w.bitmap w.data) body = .ok xs := by
  have reads := slots.mpr w.slots
  have bits : ¬ (w.bitmap.length ≠ 0 ∧ 8 * w.bitmap.length < xs.length) := by have := w.bits; omega
  have rows : xs.length ≤ ipc.rows := w.metadata.budget
  simp [readBody, record, Nat.not_lt.mpr w.size, Nat.not_lt.mpr rows, w.source, w.aligned,
    w.ordered, bits, Nat.not_lt.mpr w.words, reads, bind, Except.bind, pure, Except.pure]

private theorem guarded {p : Prop} [Decidable p] {err : Arrow.Error} {rest : Except Arrow.Error Counts}
    (h : (if p then .error err else rest) = .ok xs) : ¬ p ∧ rest = .ok xs := by
  split at h <;> first | contradiction | exact ⟨by assumption, h⟩

private theorem original (m : Feather.V2.Temporal.Metadata.BatchAt ipc msg batch body.len)
    (h : readBody ipc batch body = .ok xs) :
    Nonempty (RecordAt ipc msg body xs) ∧ batch.rowCount = xs.length := by
  unfold readBody at h
  obtain ⟨size, h⟩ := guarded h
  obtain ⟨_, h⟩ := guarded h
  obtain ⟨wf, h⟩ := guarded h
  obtain ⟨align, h⟩ := guarded h
  split at h <;> try contradiction
  rename_i node ns
  split at h <;> try contradiction
  rename_i bm buf bs
  obtain ⟨layout, h⟩ := guarded h
  obtain ⟨bitmapSize, h⟩ := guarded h
  obtain ⟨words, h⟩ := guarded h
  cases read : (List.range node.length).mapM (readSlot (sliceBuffer body bm) (sliceBuffer body buf)) with
  | error err => simp [read, bind, Except.bind] at h
  | ok ys =>
    simp only [read, bind, Except.bind] at h
    split at h <;> try contradiction
    rename_i count
    cases Except.ok.inj h
    have wire := slots.mp read
    have len : node.length = xs.length := by simpa using wire.length_eq
    rw [len] at wire
    have shape := not_or.mp layout
    have rows := (not_not.mp shape.1).symm.trans len
    have eq : batch = record xs bm buf := by
      have c := not_not.mp count
      cases batch; cases node
      dsimp only at rows ns bs c len
      rw [rows, ns, bs, len, ← c]
      rfl
    exact ⟨⟨⟨bm, buf, eq ▸ m, by simpa using wf, not_not.mp align, by omega,
      not_not.mp shape.2, by omega, by omega, wire⟩⟩, rows⟩

variable {limits : Arrow.ObservationLimits} {sch : KBytes} {prior : Nat} {f : Field}

public theorem read_iff :
    readRecord limits sch msg body prior = .ok ⟨f, xs⟩ ↔
      SchemaMessage limits.ipc sch f ∧ Nonempty (RecordAt limits.ipc msg body xs) ∧
      prior + xs.length ≤ limits.totalRows ∧ prior + xs.length ≤ limits.totalCells := by
  constructor
  · intro h
    unfold readRecord at h
    cases hs : readSchema limits.ipc sch <;> simp only [hs, bind, Except.bind] at h
    · contradiction
    cases hm : Arrow.readMessage limits.ipc msg <;> simp only [hm] at h
    · contradiction
    rename_i m
    rcases m with ⟨header, len⟩
    cases header <;> try contradiction
    rename_i batch
    dsimp only at h
    by_cases size : len ≠ body.len
    · rw [ite_eq_left size] at h; contradiction
    rw [ite_eq_right size] at h
    rw [not_not.mp size] at hm
    cases cap : Arrow.Body.checkBudget limits 1 (prior + batch.rowCount) <;> simp only [cap] at h
    · contradiction
    cases hb : readBody limits.ipc batch body <;> simp only [hb] at h
    · contradiction
    cases Except.ok.inj h
    obtain ⟨metadata⟩ := record_iff.mp hm
    obtain ⟨w, rows⟩ := original metadata hb
    refine ⟨schema_iff.mp hs, w, ?_⟩
    simp only [Arrow.Body.checkBudget, rows, Nat.one_mul] at cap
    split at cap <;> try contradiction
    split at cap <;> try contradiction
    exact ⟨by omega, by omega⟩
  · rintro ⟨schema, ⟨w⟩, rows, cells⟩
    have hs := schema_iff.mpr schema
    have hm := record_iff.mpr ⟨w.metadata⟩
    have cap : Arrow.Body.checkBudget limits 1 (prior + (record xs w.bitmap w.data).rowCount) = .ok () := by
      simp [Arrow.Body.checkBudget, record, Nat.not_lt.mpr rows, Nat.not_lt.mpr cells]
    simp [readRecord, hs, hm, cap, read_body w, bind, Except.bind, pure, Except.pure]

public theorem accepted_iff (schema : SchemaMessage limits.ipc sch f) (w : RecordAt limits.ipc msg body xs) :
    (∃ r, readRecord limits sch msg body prior = .ok r) ↔
      prior + xs.length ≤ limits.totalRows ∧ prior + xs.length ≤ limits.totalCells := by
  constructor
  · rintro ⟨⟨g, ys⟩, read⟩
    obtain ⟨_, ⟨v⟩, rest⟩ := read_iff.mp read
    have eq := Except.ok.inj ((record_iff.mpr ⟨v.metadata⟩).symm.trans (record_iff.mpr ⟨w.metadata⟩))
    have len : ys.length = xs.length :=
      congrArg Arrow.RecordBatch.rowCount
        (Arrow.MessageHeader.recordBatch.inj (congrArg Arrow.Message.header eq))
    rwa [len] at rest
  · exact fun cap => ⟨_, read_iff.mpr ⟨schema, ⟨w⟩, cap⟩⟩

end Silmaril.Proofs.Formats.Feather.V2.Temporal.Duration
