module

public import Silmaril.Formats.Feather.Lattice.Lossless.Recursive.Defs
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Recursive.Typing
import Silmaril.Formats.Feather.V2.Recursive.File.Traversal.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events.Thms
import Silmaril.Formats.Arrow.Events.Thms
import Silmaril.Semantics.Relational.Scan.Thms

namespace Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Recursive

open Silmaril.Formats Silmaril.Relational
open Arrow.RecursiveSchema (Field Schema)
open Arrow.RecursiveSchema.Batch (Limits)
open Arrow.RecursiveSchema.Stream.Events (Signature Value signature declarations fieldName
  eraseBatch eraseRow projectObservation projectTrace)
open Feather.V2.Recursive.Position (IndexAt)
open Feather.V2.Recursive.File (Selected)
open Feather.V2.Recursive.File.Traversal (Counts Failure Ordered Framed Fits total cuts)
open Feather.Lattice.Lossless.Recursive

variable {limits : Limits} {cap : Counts} {input : KBytes} {schema : Schema}
  {fs : List Field} {xs : List Selected}

private theorem source_eq (a : Admitted limits cap input schema xs) :
    Feather.V2.Recursive.File.Traversal.read limits cap input = .ok ⟨schema, xs, total xs⟩ := by
  obtain ⟨_, ⟨ix⟩, records, bounded⟩ := a
  exact Feather.V2.Recursive.File.Traversal.whole_eq ix records bounded

public theorem typed (a : Admitted limits cap input schema xs) : Typed schema.fields xs :=
  read_typed (source_eq a)

public theorem eager_eq (a : Admitted limits cap input schema xs) :
    eager limits cap input = .ok ⟨signature schema.fields, trace schema.fields xs (typed a)⟩ := by
  unfold eager
  split
  · rename_i e h
    rw [source_eq a] at h
    contradiction
  · rename_i out h
    have eq := Except.ok.inj (h.symm.trans (source_eq a))
    subst out
    rfl

public theorem error_iff (e : Failure) :
    eager limits cap input = .error e ↔ Feather.V2.Recursive.File.Traversal.read limits cap input = .error e := by
  unfold eager
  split <;> simp_all

public theorem eager_iff {bs : List Arrow.FileBlock} (ix : IndexAt limits.schema input schema bs)
    (frames : Framed limits schema input bs) (result : Σ sig : Signature, Trace sig) :
    eager limits cap input = .ok result ↔ ∃ xs, Ordered limits schema input bs xs ∧
      Fits cap (total xs) ∧ ∃ h : Typed schema.fields xs,
        result = ⟨signature schema.fields, trace schema.fields xs h⟩ := by
  constructor
  · intro ok
    cases src : Feather.V2.Recursive.File.Traversal.read limits cap input with
    | error e => rw [(error_iff e).mpr src] at ok; contradiction
    | ok out =>
      obtain ⟨_, records, used, fit⟩ := (Feather.V2.Recursive.File.Traversal.whole_iff ix frames out).mp src
      rw [used] at fit
      have a : Admitted limits cap input schema out.batches := ⟨bs, ⟨ix⟩, records, fit⟩
      exact ⟨out.batches, records, fit, typed a, Except.ok.inj (ok.symm.trans (eager_eq a))⟩
  · rintro ⟨xs, records, fit, h, rfl⟩
    exact eager_eq ⟨bs, ⟨ix⟩, records, fit⟩

public theorem batches (h : Typed fs xs) :
    (trace fs xs h).batches.map eraseBatch = xs.map Selected.observation := by
  simp only [trace, List.map_map]
  calc
    _ = xs.attach.map (fun x => x.val.observation) := by
      apply List.map_congr_left
      intro x _
      exact Arrow.RecursiveSchema.Stream.Events.eraseBatch_ofBatch fs _ _ (h x.val x.property).1
    _ = _ := by simp

public theorem flattened (h : Typed fs xs) :
    (trace fs xs h).rows.map eraseRow = flat xs := by
  have eq := congrArg (fun bs : List Arrow.RecursiveSchema.Batch.Rows.Observation =>
    bs.flatMap (·.rows)) (batches h)
  simpa [Arrow.Events.Trace.rows, eraseBatch, List.map_flatMap, List.flatMap_map, flat] using eq

public theorem shape (h : Typed fs xs) :
    declarations (signature fs) = fs.map (fun f => (fieldName f, f)) ∧
      (trace fs xs h).batches.map (·.rowCount) = cuts xs ∧
      (trace fs xs h).collect.table.rowCount = (total xs).rows := by
  have eq := congrArg (fun bs : List Arrow.RecursiveSchema.Batch.Rows.Observation =>
    bs.map (·.rowCount)) (batches h)
  have counts : (trace fs xs h).batches.map (·.rowCount) = cuts xs := by
    simpa [List.map_map, Function.comp_def, eraseBatch, cuts] using eq
  refine ⟨Arrow.RecursiveSchema.Stream.Events.declarations_signature fs, counts, ?_⟩
  simp [Scan.Observation.rowCount, Arrow.Events.Trace.collect, Arrow.Events.Trace.rows,
    total, Counts.add, ← counts]

private theorem signature_inj {a b : Schema} (eq : signature a.fields = signature b.fields) : a = b := by
  have decl := congrArg (fun s : Signature => (declarations s).map Prod.snd) eq
  simp [Arrow.RecursiveSchema.Stream.Events.declarations_signature, List.map_map, Function.comp_def] at decl
  exact congrArg Schema.mk decl

private theorem erase_inj {sig : Signature} :
    Function.Injective (eraseRow (source := sig)) := by
  intro l r eq
  funext i
  have same := congrArg (fun row : Arrow.RecursiveSchema.Batch.Rows.Row => row[i.val]?) eq
  simp [eraseRow, Arrow.RecursiveSchema.Stream.Events.untypeRow, i.isLt] at same
  cases a : l i <;> cases b : r i <;> simp [a, b] at same ⊢
  exact Subtype.ext same

private theorem rows_iff {ys : List Selected} (h : Typed fs xs) (g : Typed fs ys) :
    (trace fs xs h).rows = (trace fs ys g).rows ↔ flat xs = flat ys := by
  rw [← flattened h, ← flattened g]
  exact ⟨congrArg _, fun eq => erase_inj.list_map eq⟩

public theorem agreement {other : Schema} {ys : List Selected} {lim : Limits} {budget : Counts} {data : KBytes}
    (a : Admitted limits cap input schema xs) (b : Admitted lim budget data other ys) :
    Arrow.Events.EventStream.Equivalent (eager limits cap input) (eager lim budget data) ↔
      schema = other ∧ flat xs = flat ys := by
  rw [eager_eq a, eager_eq b]
  constructor
  · intro eq
    have same := signature_inj (Arrow.Events.EventStream.equivalent_open_schema eq)
    subst other
    exact ⟨rfl, (rows_iff _ _).mp (Arrow.Events.EventStream.equivalent_open_iff.mp eq).1⟩
  · rintro ⟨rfl, rows⟩
    exact Arrow.Events.EventStream.equivalent_open_iff.mpr ⟨(rows_iff _ _).mpr rows, rfl⟩

public theorem tables_iff {other : Schema} {ys : List Selected} {lim : Limits} {budget : Counts} {data : KBytes}
    (a : Admitted limits cap input schema xs) (b : Admitted lim budget data other ys) :
    (trace schema.fields xs (typed a)).collect.table = (trace other.fields ys (typed b)).collect.table ↔
      schema = other ∧ flat xs = flat ys := by
  rw [← agreement a b, eager_eq a, eager_eq b]
  simp [Arrow.Events.EventStream.Equivalent, Arrow.Events.EventStream.collect, Except.map,
    Arrow.Events.Trace.collect, trace]

public theorem projected (h : Typed fs xs) (p : Scan.Projection (signature fs)) :
    let t := projectTrace p (trace fs xs h)
    t.batches.map eraseBatch = xs.map (fun x => projectObservation p x.observation) ∧
      t.batches.map (·.rowCount) = cuts xs ∧ t.rows = p.project (trace fs xs h).rows ∧
      t.collect.table.rowCount = (total xs).rows ∧ t.termination = .eos := by
  have rows := Arrow.RecursiveSchema.Stream.Events.projectTrace_rows p (trace fs xs h)
  refine ⟨?_, (Arrow.RecursiveSchema.Stream.Events.projectTrace_counts p _).trans (shape h).2.1,
    rows, ?_, rfl⟩
  · have each (event : Arrow.Events.Batch (signature fs) Value) :
        eraseBatch (p.projectColumns event) = projectObservation p (eraseBatch event) :=
      Arrow.RecursiveSchema.Stream.Events.eraseBatchWith_projectColumns p event
    have eq := congrArg (List.map (projectObservation p)) (batches h)
    simpa [projectTrace, List.map_map, Function.comp_def, each] using eq
  · change (projectTrace p (trace fs xs h)).rows.length = _
    rw [rows, Scan.Projection.length_project]
    exact (shape h).2.2

public theorem filtered (h : Typed fs xs) (p : Scan.Projection (signature fs))
    (pred : Scan.Predicate (signature fs) Value) :
    let t := trace fs xs h
    let kept := t.scan p pred
    kept.rows = p.project (Scan.select pred t.rows) ∧
      kept.collect.table.rowCount = (Scan.select pred t.rows).length ∧
      kept.batches.map (·.rowCount) = t.batches.map (fun e => (Scan.select pred e.toRows).length) ∧
      kept.termination = .eos := by
  let t := trace fs xs h
  refine ⟨t.rows_scan p pred, t.rowCount_scan p pred, ?_, rfl⟩
  simp [Arrow.Events.Trace.scan, List.map_map, Function.comp_def, AlignedColumns.ofRows]

end Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Recursive
