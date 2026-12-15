module

public import Silmaril.Formats.Feather.V2.Recursive.File.Traversal.Defs
import Silmaril.Formats.Feather.V2.Recursive.File.Thms
import Silmaril.Formats.Feather.V2.Recursive.Position.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Recursive.File.Traversal

open Silmaril.Formats
open Arrow (FileBlock)
open Arrow.RecursiveSchema (Schema)
open Arrow.RecursiveSchema.Batch (Limits)
open Feather.V2.Recursive.Position (IndexAt RecordAt Extents charge)
open Feather.V2.Recursive.File
open Feather.V2.Recursive.File.Traversal

variable {limits : Limits} {cap : Counts} {schema : Schema} {input : KBytes}
  {b : FileBlock} {bs : List FileBlock} {x : Selected} {xs : List Selected}

public theorem bound_read (h : Binds limits schema input b x) :
    readBlock limits schema input b = .ok x := by
  obtain ⟨w, h⟩ := h
  exact (block_iff w x).mpr h

public theorem record_facts (h : Binds limits schema input b x) :
    ∃ w : RecordAt limits schema input b.offset, Extents w ∧ x.next = b.endOffset ∧
      x.slots = (w.record.nodes.map Arrow.FieldNode.length).sum ∧ x.slots ≤ limits.slots ∧
      x.observation.rowCount = w.record.rowCount ∧ w.record.rowCount ≤ limits.schema.ipc.rows ∧
      x.observation.rows.length = w.record.rowCount ∧
      ∀ row ∈ x.observation.rows, Arrow.RecursiveSchema.Batch.Rows.RowFits schema.fields row := by
  obtain ⟨w, ext, e, slots, p, phys, proj⟩ := h
  obtain ⟨_, _, _, _, _, len, typed⟩ := Feather.V2.Recursive.Position.exact_rows w phys proj
  obtain ⟨rows, sum, cap⟩ := charge w
  exact ⟨w, ext, e, slots.trans sum, slots.trans_le cap, proj.rowCount.trans phys.1, rows, len, typed⟩

private theorem step_ok (u : Counts) :
    step limits cap schema input u b = .ok x ↔
      readBlock limits schema input b = .ok x ∧ Fits cap (u.push x) := by
  unfold step
  by_cases fuel : u.records ≥ cap.records
  · simp [fuel, Fits, Counts.push, show ¬ u.records + 1 ≤ cap.records by omega]
  · simp only [fuel, ↓reduceIte]
    cases readBlock limits schema input b with
    | error => simp
    | ok y =>
      by_cases eq : y = x
      · subst y
        simp [Fits, Counts.push, show u.records + 1 ≤ cap.records by omega, ite_eq_iff]
      · simp [eq, ite_eq_iff]

private theorem add_cons (u : Counts) (x : Selected) (xs : List Selected) :
    u.add (x :: xs) = (u.push x).add xs := by
  simp [Counts.add, Counts.push, cuts, Nat.add_assoc, Nat.add_comm 1]

private theorem extend_cons (s : State) (x : Selected) (xs : List Selected) :
    s.extend (x :: xs) = (s.push x).extend xs := by
  simp [State.extend, State.push, add_cons, List.append_assoc]

private theorem walk_split (h : Ordered limits schema input bs xs) (tail : List FileBlock) (s : State)
    (fit : Fits cap (s.used.add xs)) :
    walk limits cap schema input s (bs ++ tail) = walk limits cap schema input (s.extend xs) tail := by
  induction h generalizing s with
  | nil => simp [State.extend, Counts.add, cuts]
  | @cons b x bs xs one rest ih =>
    rw [add_cons] at fit
    have enough : Fits cap (s.used.push x) := by
      simp only [Fits, Counts.add] at fit ⊢
      omega
    rw [List.cons_append, walk, (step_ok _).mpr ⟨bound_read one, enough⟩, extend_cons]
    exact ih (s.push x) fit

public theorem resume {all tail : List FileBlock} (ix : IndexAt limits.schema input schema all)
    (split : all = bs ++ tail) (h : Ordered limits schema input bs xs) (fit : Fits cap (total xs)) :
    read limits cap input = walk limits cap schema input ⟨total xs, xs.reverse⟩ tail := by
  simp only [Feather.V2.Recursive.File.Traversal.read, index_eq ix, split]
  simpa [State.extend, total] using walk_split h tail {} fit

public theorem whole_eq (ix : IndexAt limits.schema input schema bs)
    (h : Ordered limits schema input bs xs) (fit : Fits cap (total xs)) :
    read limits cap input = .ok ⟨schema, xs, total xs⟩ := by
  simpa [walk, State.result] using resume ix (List.append_nil bs).symm h fit

private theorem walk_sound {s : State} {out : Observed} (frames : Framed limits schema input bs)
    (fit : Fits cap s.used) (ok : walk limits cap schema input s bs = .ok out) :
    ∃ ys, Ordered limits schema input bs ys ∧ Fits cap (s.used.add ys) ∧
      out = (s.extend ys).result schema := by
  induction bs generalizing s with
  | nil =>
    refine ⟨[], .nil, ?_, ?_⟩
    · simpa [Counts.add, cuts] using fit
    · simpa [walk, State.extend, Counts.add, cuts] using ok.symm
  | cons b bs ih =>
    cases next : step limits cap schema input s.used b with
    | error => simp [walk, next] at ok
    | ok x =>
      obtain ⟨src, enough⟩ := (step_ok _).mp next
      obtain ⟨w⟩ := frames b (by simp)
      have one : Binds limits schema input b x := ⟨w, (block_iff w x).mp src⟩
      have rest : Framed limits schema input bs := fun a mem => frames a (by simp [mem])
      simp only [walk, next] at ok
      obtain ⟨ys, hy, cap, done⟩ := ih rest (s := s.push x) enough ok
      exact ⟨x :: ys, .cons one hy, by rw [add_cons]; exact cap, by rw [extend_cons]; exact done⟩

public theorem whole_iff (ix : IndexAt limits.schema input schema bs) (frames : Framed limits schema input bs)
    (out : Observed) :
    read limits cap input = .ok out ↔
      out.schema = schema ∧ Ordered limits schema input bs out.batches ∧
        out.used = total out.batches ∧ Fits cap out.used := by
  constructor
  · intro ok
    simp only [Feather.V2.Recursive.File.Traversal.read, index_eq ix] at ok
    obtain ⟨ys, hy, fit, rfl⟩ := walk_sound frames (by simp [Fits]) ok
    simpa [State.extend, State.result, total] using And.intro hy fit
  · cases out with
    | mk other ys used =>
      dsimp only
      rintro ⟨rfl, h, rfl, fit⟩
      exact whole_eq ix h fit

end Silmaril.Proofs.Formats.Feather.V2.Recursive.File.Traversal
