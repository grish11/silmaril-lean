module

public import Silmaril.Formats.Feather.Lattice.Lossless.ByteView.Mixed.Defs
import Silmaril.Formats.Feather.V2.ByteView.Mixed.File.Thms
import Silmaril.Semantics.Relational.Scan.Thms

namespace Silmaril.Proofs.Formats.Feather.Lattice.Lossless.ByteView.Mixed

open Silmaril.Relational
open Silmaril.Formats.Feather
open Silmaril.Formats.Arrow.MixedFlat
open Silmaril.Formats.Feather.Lattice.Lossless.ByteView.Mixed
open V2.ByteView.Mixed.File (rows)

variable {fs gs : List Field} {rs ts : List Observed}
  {es : List (Events.Batch (Events.schema fs))} {ds : List (Events.Batch (Events.schema gs))}

public theorem native_height (h : List.Forall₂ (Events.Agrees (Events.schema fs)) rs es) :
    (observe es).rowCount = rows rs := by
  rw [observe, Scan.Observation.rowCount_ofColumns]
  exact congrArg List.sum (V2.ByteView.Mixed.File.cuts h)

public theorem native_slots (h : List.Forall₂ (Events.Agrees (Events.schema fs)) rs es)
    (i : Fin fs.length) : flat es i = nativeSlots fs rs i := by
  induction h with
  | nil => rfl
  | @cons r e rs es head _ ih =>
    have col := head.2.2 i
    cases pos : r.columns[i.val]? with
    | none => simp [pos] at col
    | some pair =>
      simp only [pos, Option.map_some, Option.some.injEq, Prod.mk.injEq] at col
      unfold nativeSlots flat at ih ⊢
      simp only [List.flatMap_cons, pos, Option.map_some, Option.getD_some, col.2, ih]
      rfl

private theorem fields_eq (eq : typed (Events.schema fs) = typed (Events.schema gs)) : fs = gs := by
  let fields (s : Scan.Schema (String × Bool) Kind) :=
    List.ofFn fun i => Field.mk (s.kind i).1.1 (s.kind i).1.2 (s.kind i).2
  have recover (ls : List Field) : fields (typed (Events.schema ls)) = ls := List.ofFn_get ls
  exact (recover fs).symm.trans ((congrArg fields eq).trans (recover gs))

public theorem same_iff (left : List.Forall₂ (Events.Agrees (Events.schema fs)) rs es)
    (right : List.Forall₂ (Events.Agrees (Events.schema gs)) ts ds) :
    observe es = observe ds ↔ fs = gs ∧ rows rs = rows ts ∧ nativeSlots fs rs = nativeSlots fs ts := by
  constructor
  · intro same
    have fields := fields_eq (congrArg Scan.Observation.schema same)
    subst gs
    have eq : (columns es).toRows = (columns ds).toRows := eq_of_heq (Scan.Observation.mk.inj same).2
    have cols : columns es = columns ds := AlignedColumns.rowsEquiv.symm.injective eq
    refine ⟨rfl, (native_height left).symm.trans ((congrArg Scan.Observation.rowCount same).trans
      (native_height right)), funext fun i => ?_⟩
    exact (native_slots left i).symm.trans ((congrArg (fun c => c.values i) cols).trans (native_slots right i))
  · rintro ⟨rfl, h, v⟩
    have count : height es = height ds := by
      unfold height
      rw [V2.ByteView.Mixed.File.cuts left, V2.ByteView.Mixed.File.cuts right]
      exact h
    have eq : columns es = columns ds := AlignedColumns.ext count (funext fun i =>
      (native_slots left i).trans ((congrFun v i).trans (native_slots right i).symm))
    exact congrArg (Scan.Observation.ofColumns _) eq

public theorem visible_eq (left : List.Forall₂ (Events.Agrees (Events.schema fs)) rs es)
    (right : List.Forall₂ (Events.Agrees (Events.schema gs)) ts ds) (same : observe es = observe ds) :
    charges fs rs = charges gs ts := by
  obtain ⟨rfl, _, slots⟩ := (same_iff left right).mp same
  unfold charges
  rw [slots]

public theorem checked_eq (same : observe es = observe ds) (ns : List Nat) :
    (check (Events.schema fs) ns).map (project es) =
      (check (Events.schema gs) ns).map (project ds) := by
  have fields := fields_eq (congrArg Scan.Observation.schema same)
  subst gs
  have eq : (columns es).toRows = (columns ds).toRows := eq_of_heq (Scan.Observation.mk.inj same).2
  unfold project
  rw [eq]

variable {sig : Signature} (events : List (Events.Batch sig)) (p : Scan.Projection sig)

public theorem projection :
    (project events p).schema = typed p.schema ∧
    (project events p).rowCount = (observe events).rowCount ∧
    ∀ i, (AlignedColumns.ofRows (project events p).rows).values i = flat events (p.index i) := by
  refine ⟨rfl, (lift p).length_project _, fun i => ?_⟩
  change (AlignedColumns.rowsEquiv ((lift p).project (AlignedColumns.rowsEquiv.symm (columns events)))).values i = _
  rw [← (lift p).rowsEquiv_projectColumns, Equiv.apply_symm_apply]
  rfl

public theorem project_events :
    project events p = observe (events.map p.projectColumns) := by
  unfold project observe
  rw [← (lift p).observe_projectColumns]
  have cols : (lift p).projectColumns (columns events) = columns (events.map p.projectColumns) := by
    apply AlignedColumns.ext
    · simp [columns, height, List.map_map, Function.comp_def]
    · funext i
      induction events with
      | nil => rfl
      | cons e es ih => exact congrArg (fun xs => (e.values (p.index i)).map (slot _) ++ xs) ih
  rw [cols]
  rfl

end Silmaril.Proofs.Formats.Feather.Lattice.Lossless.ByteView.Mixed
