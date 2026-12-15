module

public import Silmaril.Formats.Feather.Lattice.Lossless.Temporal.Date64.Defs
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Temporal.Date64.Agreement
import Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Dispatch.Thms
import Silmaril.Formats.Feather.V2.Temporal.Thms
import Silmaril.Formats.DateInterop.Thms

namespace Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Temporal.Date64

open Silmaril.Formats Silmaril.Formats.Feather
open V2.Temporal.Date64.Mixed
open Silmaril.Formats.Feather.Lattice.Lossless.Temporal.Date64

private theorem physical {rows : Nat} {body : KBytes} {g : Arrow.MixedFlat.Group rows}
    {f : Arrow.SchemaReader.Field} {t : Field} {x : Raw}
    (bind : Binding f t) (w : Physical body g t x) : Fits rows f x := by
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

private theorem columns {rows : Nat} {body : KBytes} {gs : List (Arrow.MixedFlat.Group rows)}
    {fs : List Arrow.SchemaReader.Field} {ts : List Field} {xs : List Raw}
    (bind : List.Forall₂ Binding fs ts) (w : PhysicalColumns body ts gs xs) :
    List.Forall₂ (Fits rows) fs xs := by
  induction w generalizing fs with
  | nil => cases bind; exact .nil
  | cons col _ ih =>
    cases bind with
    | cons b rest => exact .cons (physical b col) (ih rest)

variable {limits : Dispatch.Limits} {input : KBytes} {ix : File.Index} {es : List Dispatch.Entry}

private theorem block {w : File.IndexAt limits.observation.ipc input ix} {e : Dispatch.Entry}
    (b : Dispatch.BlockAt limits w e) : List.Forall₂ (Fits e.batch.rows) ix.schema.fields e.batch.values := by
  have header := V2.Temporal.Metadata.Date64.Mixed.read_schema w.message
  cases b with
  | plain p =>
    have eq := Except.ok.inj (header.symm.trans (V2.Temporal.Metadata.Date64.Mixed.read_schema p.record.header))
    rw [eq, ← p.rows, ← p.slots]
    exact columns p.record.binding p.record.columns
  | compressed _ r =>
    have eq := Except.ok.inj (header.symm.trans (V2.Temporal.Metadata.Date64.Mixed.read_schema r.header))
    rw [eq]
    exact columns r.binding r.columns

/-- This inverse is used exclusively on pairs related by Observes. -/
private def words : Column → Raw
  | .mixed c => .mixed c
  | .date .day ds => .days (ds.map fun d => d.bind DateInterop.Date32.ofCivil?)
  | .date .millisecond ds => .millis (ds.map fun d => d.bind DateInterop.Date64.ofCivil?)

private theorem recover {xs : List Raw} {cs : List Column} (h : List.Forall₂ Observes xs cs) :
    cs.map words = xs := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    rw [List.map_cons, ih]
    cases h with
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
    out.schema = ix.schema ∧ out.batches.map Result.rowCount = es.map (fun e => e.batch.rows) ∧
      ∀ x, Native out x ↔ Represents ix.schema.fields (es.map Dispatch.Entry.batch) x := by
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
      File.Budget limits.observation ix (Dispatch.totalRows es) ∧
      (∀ e ∈ es, Dispatch.LocalFits limits input e) ∧
      (∀ e ∈ es, Aligned e.batch.values) ∧ (∀ f ∈ ix.schema.fields, f.nullable = true) := by
  constructor
  · rintro ⟨out, r, x, nat, _⟩
    obtain ⟨cap, localFit, whole⟩ := (Dispatch.whole_accepted_iff w).mp ⟨out, r⟩
    exact ⟨cap, localFit, whole, (((read_native w r).2.2 x).mp nat).1⟩
  · rintro ⟨cap, localFit, whole, nullable⟩
    obtain ⟨out, r⟩ := (Dispatch.whole_accepted_iff w).mpr ⟨cap, localFit, whole⟩
    refine ⟨out, r, ?_⟩
    have obs := (read_native w r).2.2
    simp_rw [obs]
    apply representable nullable
    intro b hb
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
    exact ⟨block (w.records e he), whole e he⟩

end Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Temporal.Date64
