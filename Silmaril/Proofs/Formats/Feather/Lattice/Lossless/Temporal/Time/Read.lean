module

public import Silmaril.Formats.Feather.Lattice.Lossless.Temporal.Time.Defs
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Temporal.Time.Agreement
import Silmaril.Formats.Feather.V2.Temporal.Time.Mixed.Dispatch.Thms
import Silmaril.Formats.Feather.V2.Temporal.Thms
import Silmaril.Formats.DateInterop.Thms

namespace Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Temporal.Time

open Silmaril.Formats Silmaril.Formats.Feather
open V2.Temporal.Time.Mixed
open V2.Temporal.Date64.Mixed.Dispatch (Limits)
open Silmaril.Formats.Feather.Lattice.Lossless.Temporal.Time

private theorem companion {rows : Nat} {body : KBytes} {g : Arrow.MixedFlat.Group rows}
    {f : Arrow.SchemaReader.Field} {t : V2.Temporal.Date64.Mixed.Field} {x : V2.Temporal.Date64.Mixed.Raw}
    (bind : V2.Temporal.Date64.Mixed.Binding f t) (w : V2.Temporal.Date64.Mixed.Physical body g t x) :
    Lattice.Lossless.Temporal.Date64.Fits rows f x := by
  cases w with
  | @mixed field c col =>
    cases bind with
    | mixed b =>
      have shape := V2.Temporal.columns_shape (.cons col .nil)
      cases shape with
      | cons h _ =>
        cases b <;> cases c <;> first | exact ⟨_, rfl, h⟩ | exact False.elim h
  | days col =>
    cases bind
    have shape := V2.Temporal.columns_shape (.cons col .nil)
    cases shape with
    | cons h _ => exact ⟨_, rfl, h⟩
  | millis _ node _ _ _ =>
    cases bind
    exact ⟨_, rfl, (congrArg Arrow.FieldNode.length node).symm.trans g.rowsExact⟩

private theorem physical {rows : Nat} {body : KBytes} {g : Arrow.MixedFlat.Group rows}
    {f : Field} {x : Raw} (w : Physical body g f x) : Fits rows f x := by
  cases w with
  | @time name u xs _ _ _ node _ _ _ =>
    exact ⟨xs, ite_eq_left rfl, (congrArg Arrow.FieldNode.length node).symm.trans g.rowsExact⟩
  | other bind col => exact companion bind col

private theorem columns {rows : Nat} {body : KBytes} {gs : List (Arrow.MixedFlat.Group rows)}
    {fs : List Field} {xs : List Raw} (len : gs.length = fs.length)
    (w : List.Forall₂ (fun p x => Physical body p.2 p.1 x) (fs.zip gs) xs) :
    List.Forall₂ (Fits rows) fs xs := by
  induction fs generalizing gs xs with
  | nil => cases w; exact .nil
  | cons f fs ih =>
    cases gs with
    | nil => simp at len
    | cons g gs =>
      cases w with
      | cons h rest => exact .cons (physical h) (ih (by simpa using len) rest)

variable {limits : Limits} {input : KBytes} {ix : File.Index} {es : List Dispatch.Entry}

private theorem block {w : File.IndexAt limits.observation.ipc input ix} {e : Dispatch.Entry}
    (b : Dispatch.BlockAt limits w e) : List.Forall₂ (Fits e.batch.rows) ix.fields e.batch.values := by
  have header := V2.Temporal.Time.Mixed.read_schema w.message
  cases b with
  | plain p =>
    have eq := Except.ok.inj (header.symm.trans (V2.Temporal.Time.Mixed.read_schema p.record.header))
    rw [eq, ← p.rows, ← p.slots]
    exact columns (by simpa using congrArg List.length p.record.assignment.fieldsExact) p.record.columns
  | compressed _ r =>
    have eq := Except.ok.inj (header.symm.trans (V2.Temporal.Time.Mixed.read_schema r.header))
    simp only [eq]
    exact columns (by simpa using congrArg List.length r.assignment.fieldsExact) r.columns

/-- This inverse is used exclusively on pairs related by Observes. -/
private def words : Column → Raw
  | .time u xs => .time u xs
  | .other (.mixed c) => .other (.mixed c)
  | .other (.date .day ds) => .other (.days (ds.map fun d => d.bind DateInterop.Date32.ofCivil?))
  | .other (.date .millisecond ds) => .other (.millis (ds.map fun d => d.bind DateInterop.Date64.ofCivil?))

private theorem recover {xs : List Raw} {cs : List Column} (h : List.Forall₂ Observes xs cs) :
    cs.map words = xs := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    rw [List.map_cons, ih]
    cases h with
    | time => rfl
    | other col =>
      cases col with
      | mixed => rfl
      | days =>
        have step (x : Option Int32) :
            (x.map DateInterop.Date32.toCivil).bind DateInterop.Date32.ofCivil? = x := by
          cases x <;> simp
        simp [words, List.map_map, Function.comp_def, step]
      | millis slots => simp only [words, V2.Temporal.Date64.recover slots]

private theorem original {bs : List File.Batch} {ys : List Result}
    (pairs : List.Forall₂ (File.Observed ix) bs ys) :
    ys.map (fun y => File.Batch.mk y.rowCount (y.columns.map words)) = bs := by
  induction pairs with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, ih, h.2.1, recover h.2.2]

public theorem read_native {out : File.Table} (w : Dispatch.FileAt limits input ix es)
    (r : Dispatch.read limits input = .ok out) :
    out.fields = ix.fields ∧ out.batches.map Result.rowCount = es.map (fun e => e.batch.rows) ∧
      ∀ x, Native out x ↔ Represents ix.fields (es.map Dispatch.Entry.batch) x := by
  obtain ⟨_, _, eq, pairs⟩ := (Dispatch.whole_iff w out).mp r
  have inv := original pairs
  refine ⟨eq, ?_, fun x => ?_⟩
  · simpa [List.map_map, Function.comp_def] using congrArg (List.map File.Batch.rows) inv
  unfold Native
  rw [eq]
  constructor
  · rintro ⟨bs, obs, rep⟩
    have same := (original (ix := ix) obs).symm.trans inv
    exact same ▸ rep
  · exact fun rep => ⟨_, pairs, rep⟩

public theorem admitted_iff (w : Dispatch.FileAt limits input ix es) :
    (∃ out, Dispatch.read limits input = .ok out ∧ ∃! x, Native out x) ↔
      Admitted limits input ix es := by
  constructor
  · rintro ⟨out, r, _⟩
    exact (Dispatch.whole_accepted_iff w).mp ⟨out, r⟩
  · rintro ⟨cap, localFit, whole⟩
    obtain ⟨out, r⟩ := (Dispatch.whole_accepted_iff w).mpr ⟨cap, localFit, whole⟩
    refine ⟨out, r, ?_⟩
    have obs := (read_native w r).2.2
    simp_rw [obs]
    apply representable
    intro b hb
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
    exact ⟨block (w.records e he), whole e he⟩

public theorem common_iff {other : Limits} {data : KBytes} {jx : File.Index} {entries : List Dispatch.Entry}
    (w : Dispatch.FileAt limits input ix es) (v : Dispatch.FileAt other data jx entries) :
    let left := es.map Dispatch.Entry.batch
    let right := entries.map Dispatch.Entry.batch
    (∃ a b x, Dispatch.read limits input = .ok a ∧ Dispatch.read other data = .ok b ∧
      Native a x ∧ Native b x) ↔
      Admitted limits input ix es ∧ Admitted other data jx entries ∧
      ix.fields = jx.fields ∧ height left = height right ∧ flat ix.fields left = flat ix.fields right := by
  constructor
  · rintro ⟨a, b, x, ra, rb, hx, hy⟩
    exact ⟨(Dispatch.whole_accepted_iff w).mp ⟨a, ra⟩, (Dispatch.whole_accepted_iff v).mp ⟨b, rb⟩,
      (same_iff (((read_native w ra).2.2 x).mp hx) (((read_native v rb).2.2 x).mp hy)).mp rfl⟩
  · rintro ⟨ha, hb, eq⟩
    obtain ⟨a, ra, x, hx, _⟩ := (admitted_iff w).mpr ha
    obtain ⟨b, rb, y, hy, _⟩ := (admitted_iff v).mpr hb
    have same := (same_iff (((read_native w ra).2.2 x).mp hx) (((read_native v rb).2.2 y).mp hy)).mpr eq
    exact ⟨a, b, x, ra, rb, hx, same ▸ hy⟩

end Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Temporal.Time
