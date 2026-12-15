module

public import Silmaril.Formats.Feather.V2.Temporal.Time.Defs
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.Inversion
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.Body
import Silmaril.Formats.Feather.V2.Temporal.Inversion.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.Time

open Silmaril.Formats
open Silmaril.Formats.Feather.V2.Temporal.Time
open Silmaril.Formats.Feather.V2.Temporal.Inversion (record_iff)

variable {limits : Arrow.ObservationLimits} {sch msg body : KBytes} {prior : Nat}
  {f : Field} {xs : Counts}

public theorem read_iff :
    readRecord limits sch msg body prior = .ok ⟨f, xs⟩ ↔
      SchemaMessage limits.ipc sch f ∧ Nonempty (RecordAt limits.ipc msg body f.unit xs) ∧
      prior + xs.length ≤ limits.totalRows ∧ prior + xs.length ≤ limits.totalCells ∧ Valid f.unit xs := by
  constructor
  · intro h
    unfold readRecord at h
    cases hs : readSchema limits.ipc sch <;> simp only [hs, Except.mapError, bind, Except.bind] at h
    · contradiction
    rename_i fld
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
    cases hb : readBody limits.ipc fld.unit batch body <;> simp only [hb] at h
    · contradiction
    cases Except.ok.inj h
    obtain ⟨bm, buf, rfl, w, valid⟩ := body_iff.mp hb
    obtain ⟨metadata⟩ := record_iff.mp hm
    refine ⟨schema_iff.mp hs, ⟨⟨bm, buf, metadata, w⟩⟩, ?_⟩
    simp only [Arrow.Body.checkBudget, record, Nat.one_mul] at cap
    split at cap <;> try contradiction
    split at cap <;> try contradiction
    exact ⟨by omega, by omega, valid⟩
  · rintro ⟨schema, ⟨w⟩, rows, cells, valid⟩
    have hs := schema_iff.mpr schema
    have hm := record_iff.mpr ⟨w.metadata⟩
    have hb := body_iff.mpr ⟨w.bitmap, w.data, rfl, w.payload, valid⟩
    have cap : Arrow.Body.checkBudget limits 1 (prior + (record xs w.bitmap w.data).rowCount) = .ok () := by
      simp [Arrow.Body.checkBudget, record, Nat.not_lt.mpr rows, Nat.not_lt.mpr cells]
    simp [readRecord, hs, hm, cap, hb, Except.mapError, bind, Except.bind, pure, Except.pure]

private theorem unique_slots {u : TimeUnit} {bm buf : KBytes} {is : List Nat} {ys : Counts}
    (a : List.Forall₂ (Slot u bm buf) is xs) (b : List.Forall₂ (Slot u bm buf) is ys) : xs = ys := by
  induction a generalizing ys with
  | nil => cases b; rfl
  | cons x _ ih =>
    cases b with
    | cons y rest =>
      obtain ⟨_, _, bit, word, rfl⟩ := x
      obtain ⟨_, _, bit', word', rfl⟩ := y
      rw [Option.some.inj (bit.symm.trans bit'), Option.some.inj (word.symm.trans word'), ih rest]

public theorem accepted_iff (schema : SchemaMessage limits.ipc sch f)
    (w : RecordAt limits.ipc msg body f.unit xs) :
    (∃ r, readRecord limits sch msg body prior = .ok r) ↔
      prior + xs.length ≤ limits.totalRows ∧ prior + xs.length ≤ limits.totalCells ∧ Valid f.unit xs := by
  constructor
  · rintro ⟨⟨g, ys⟩, read⟩
    obtain ⟨s, ⟨v⟩, rest⟩ := read_iff.mp read
    have field := Except.ok.inj ((schema_iff.mpr s).symm.trans (schema_iff.mpr schema))
    subst g
    have descs := Except.ok.inj ((record_iff.mpr ⟨v.metadata⟩).symm.trans (record_iff.mpr ⟨w.metadata⟩))
    simp [record] at descs
    have slots := v.payload.slots
    rw [descs.1, descs.2.2.1, descs.2.2.2] at slots
    rwa [unique_slots slots w.payload.slots] at rest
  · exact fun rest => ⟨_, read_iff.mpr ⟨schema, ⟨w⟩, rest⟩⟩

end Silmaril.Proofs.Formats.Feather.V2.Temporal.Time
