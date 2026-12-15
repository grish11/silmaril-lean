module

public import Silmaril.Formats.Feather.Lattice.Lossless.Decimal128.Defs
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Decimal128.Agreement
import Silmaril.Formats.Feather.V2.Decimal128.Mixed.Dispatch.Thms
import all Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Temporal.Duration.Read

namespace Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Decimal128

open Silmaril.Formats Silmaril.Formats.Feather
open V2.Decimal128.Mixed
open V2.Temporal.Date64.Mixed.Dispatch (Limits)
open Silmaril.Formats.Feather.Lattice.Lossless.Decimal128

private theorem physical {rows : Nat} {body : KBytes} {g : Arrow.MixedFlat.Group rows}
    {f : Field} {x : Raw} (w : Physical body g f x) : Shape rows f x := by
  cases w with
  | @decimal name u xs _ _ _ node _ =>
    exact ⟨xs, ite_eq_left rfl, (congrArg Arrow.FieldNode.length node).symm.trans g.rowsExact⟩
  | other col => exact Temporal.Duration.physical col

private theorem columns {rows : Nat} {body : KBytes} {gs : List (Arrow.MixedFlat.Group rows)}
    {fs : List Field} {xs : List Raw} (len : gs.length = fs.length)
    (w : List.Forall₂ (fun p x => Physical body p.2 p.1 x) (fs.zip gs) xs) :
    List.Forall₂ (Shape rows) fs xs := by
  induction fs generalizing gs xs with
  | nil => cases w; exact .nil
  | cons f fs ih =>
    cases gs with
    | nil => simp at len
    | cons g gs =>
      cases w with
      | cons h rest => exact .cons (physical h) (ih (by simpa using len) rest)

variable {mode : File.Mode} {limits : Limits} {input : KBytes} {ix : File.Index} {es : List Dispatch.Entry}

private theorem block {w : File.IndexAt limits.observation.ipc input ix} {e : Dispatch.Entry}
    (b : Dispatch.BlockAt limits w e) : List.Forall₂ (Shape e.batch.rows) ix.fields e.batch.values := by
  have header := V2.Decimal128.Mixed.read_schema w.message
  cases b with
  | plain p =>
    have eq := Except.ok.inj (header.symm.trans (V2.Decimal128.Mixed.read_schema p.record.header))
    rw [eq, ← p.rows, ← p.slots]
    exact columns (by simpa using congrArg List.length p.record.assignment.fieldsExact) p.record.columns
  | compressed _ r =>
    have eq := Except.ok.inj (header.symm.trans (V2.Decimal128.Mixed.read_schema r.header))
    simp only [eq]
    exact columns (by simpa using congrArg List.length r.assignment.fieldsExact) r.columns

/-- This inverse is used exclusively on pairs related by Observes. -/
private def words : Column → Raw
  | .decimal u xs => .decimal u xs
  | .other col => .other (Temporal.Duration.words col)

private theorem recover {xs : List Raw} {cs : List Column} (h : List.Forall₂ Observes xs cs) :
    cs.map words = xs := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    rw [List.map_cons, ih]
    cases h with
    | decimal => rfl
    | other col =>
      have pair := Temporal.Duration.recover (.cons col .nil)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at pair
      simp only [words, pair]

private theorem original {bs : List File.Batch} {ys : List Result}
    (pairs : List.Forall₂ (fun b r => r.fields = ix.fields ∧ r.rowCount = b.rows ∧
      List.Forall₂ Observes b.values r.columns) bs ys) :
    ys.map (fun y => File.Batch.mk y.rowCount (y.columns.map words)) = bs := by
  induction pairs with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, ih, h.2.1, recover h.2.2]

public theorem read_native {out : File.Table} (w : Dispatch.FileAt limits input ix es)
    (r : Dispatch.read mode limits input = .ok out) :
    out.fields = ix.fields ∧ out.batches.map Result.rowCount = es.map (fun e => e.batch.rows) ∧
      ∀ x, Native out x ↔ Represents ix.fields (es.map Dispatch.Entry.batch) x := by
  obtain ⟨_, _, eq, reads⟩ := (Dispatch.whole_iff w out).mp r
  have pairs : List.Forall₂ (fun b t => t.fields = ix.fields ∧ t.rowCount = b.rows ∧
      List.Forall₂ Observes b.values t.columns) (es.map Dispatch.Entry.batch) out.batches :=
    reads.imp fun _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩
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
    (∃ out, Dispatch.read mode limits input = .ok out ∧ ∃! x, Native out x) ↔
      Admitted mode limits input ix es := by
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
    exact ⟨block (w.records e he), (whole e he).1, trivial⟩

public theorem checked_admission :
    Admitted .checked limits input ix es ↔ Admitted .physical limits input ix es ∧
      ∀ e ∈ es, ∀ v ∈ e.batch.values, V2.Decimal128.Mixed.Fits v := by
  constructor
  · rintro ⟨cap, localFit, valid⟩
    exact ⟨⟨cap, localFit, fun e h => ⟨(valid e h).1, trivial⟩⟩, fun e h => (valid e h).2⟩
  · rintro ⟨⟨cap, localFit, valid⟩, precision⟩
    exact ⟨cap, localFit, fun e h => ⟨(valid e h).1, precision e h⟩⟩

public theorem checked_flat_iff (w : Dispatch.FileAt limits input ix es) :
    Admitted .checked limits input ix es ↔ Admitted .physical limits input ix es ∧
      ∀ i : Fin ix.fields.length,
        InPrecision ix.fields[i].kind (flat ix.fields (es.map Dispatch.Entry.batch) i) := by
  have shape : ∀ b ∈ es.map Dispatch.Entry.batch, List.Forall₂ (Shape b.rows) ix.fields b.values := by
    intro b hb
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
    exact block (w.records e he)
  rw [checked_admission, precision_flat shape, List.forall_mem_map]

public theorem checked_agree {other : Limits} {data : KBytes} {jx : File.Index} {entries : List Dispatch.Entry}
    (w : Dispatch.FileAt limits input ix es) (v : Dispatch.FileAt other data jx entries)
    (left : Admitted .physical limits input ix es) (right : Admitted .physical other data jx entries)
    {x : Observation} (a : Represents ix.fields (es.map Dispatch.Entry.batch) x)
    (b : Represents jx.fields (entries.map Dispatch.Entry.batch) x) :
    Admitted .checked limits input ix es ↔ Admitted .checked other data jx entries := by
  obtain ⟨fields, _, slots⟩ := (same_iff a b).mp rfl
  simp only [checked_flat_iff w, checked_flat_iff v, left, right, true_and]
  rcases jx with ⟨gs, blocks⟩
  change ix.fields = gs at fields
  subst gs
  rw [slots]

public theorem checked_native {out : File.Table} (w : Dispatch.FileAt limits input ix es)
    (h : Dispatch.read .checked limits input = .ok out) :
    Dispatch.read .physical limits input = .ok out ∧ ∃! x, Native out x := by
  obtain ⟨cap, localFit, fields, pairs⟩ := (Dispatch.whole_iff w out).mp h
  have physical := (Dispatch.whole_iff (mode := .physical) w out).mpr
    ⟨cap, localFit, fields, pairs.imp fun _ _ p => ⟨p.1, p.2.1, p.2.2.1, trivial⟩⟩
  have admitted := (Dispatch.whole_accepted_iff w).mp ⟨out, h⟩
  obtain ⟨y, read, unique⟩ := (admitted_iff w).mpr admitted
  exact ⟨physical, Except.ok.inj (read.symm.trans h) ▸ unique⟩

public theorem common_iff {rightMode : File.Mode} {other : Limits} {data : KBytes} {jx : File.Index} {entries : List Dispatch.Entry}
    (w : Dispatch.FileAt limits input ix es) (v : Dispatch.FileAt other data jx entries) :
    let left := es.map Dispatch.Entry.batch
    let right := entries.map Dispatch.Entry.batch
    (∃ a b x, Dispatch.read mode limits input = .ok a ∧ Dispatch.read rightMode other data = .ok b ∧
      Native a x ∧ Native b x) ↔
      Admitted mode limits input ix es ∧ Admitted rightMode other data jx entries ∧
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

end Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Decimal128
