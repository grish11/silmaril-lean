module

public import Silmaril.Formats.Feather.V2.Temporal.Time.Mixed.Defs
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.MixedDay.Column
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Readback
import Batteries.Data.List.Lemmas

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.Mixed

open Silmaril.Formats.Arrow
open Silmaril.Formats.Feather.V2.Temporal.Time.Mixed

variable {F C E X : Type} {rows : Nat} {nodes : List FieldNode} {counts : List Nat} {buffers : List Buffer}
  {layout : F → MixedFlat.Field} {fs : List F}

/-- The indexed traversal transports any per-group observation law. -/
public theorem mapGroups_iff (a : MixedFlat.Assignment rows (fs.map layout) nodes counts buffers)
    {read : Nat → F → MixedFlat.Group rows → Except E C} {P : F × MixedFlat.Group rows → X → Prop}
    {R : X → C → Prop} {xs : List X} {cs : List C}
    (wire : List.Forall₂ P (fs.zip a.groups) xs)
    (step : ∀ p ∈ fs.zip a.groups, ∀ i x, P p x → ∀ c, read i p.1 p.2 = .ok c ↔ R x c) :
    mapGroups layout fs a read = .ok cs ↔ List.Forall₂ R xs cs := by
  rw [mapGroups, List.mapM_eq_ok_iff_forall₂]
  generalize fs.zip a.groups = ps at *
  generalize 0 = i
  induction wire generalizing i cs with
  | nil => simp
  | @cons p x ps xs h _ ih =>
    cases cs with
    | nil => simp
    | cons c cs =>
      rw [List.zipIdx_cons, List.forall₂_cons, List.forall₂_cons]
      exact and_congr (step p (by simp) i x h c) (ih (fun q hq => step q (.tail _ hq)) _)

public theorem group_fits {n : Nat} (a : MixedFlat.Assignment rows (fs.map layout) nodes counts buffers)
    (fits : BuffersFit n 0 buffers) {p : F × MixedFlat.Group rows} (mem : p ∈ fs.zip a.groups) :
    p.1 ∈ fs ∧ p.2.field = layout p.1 ∧ BuffersFit n 0 p.2.buffers := by
  have fields := a.fieldsExact
  rw [← a.buffersExact] at fits
  generalize a.groups = gs at fields fits mem
  clear a
  induction fs generalizing gs with
  | nil => simp at mem
  | cons f fs ih =>
    cases gs with
    | nil => simp at mem
    | cons g gs =>
      obtain ⟨head, tail⟩ := List.cons.inj fields
      obtain ⟨front, back⟩ := MixedDay.split_buffers (xs := g.buffers) fits
      rcases List.mem_cons.mp mem with rfl | rest
      · exact ⟨.head _, head, front⟩
      · obtain ⟨m, eq, cap⟩ := ih _ tail back rest
        exact ⟨.tail _ m, eq, cap⟩

public theorem assigned {fs : List Silmaril.Formats.Feather.V2.Temporal.Time.Mixed.Field}
    (a : MixedFlat.Assignment rows (fs.map Field.layout) nodes [] buffers) :
    MixedFlat.assign rows (fs.map Field.layout) nodes [] buffers 0 = .ok a := by
  have primitive : ∀ g ∈ a.groups, g.field.kind.isView = false := by
    intro g hg
    obtain ⟨f, _, eq⟩ := List.mem_map.mp (a.fieldsExact ▸ List.mem_map_of_mem hg)
    rw [← eq]
    rfl
  have h := assign_groups a.groups 0 primitive
  rw [a.fieldsExact, a.nodesExact, a.buffersExact] at h
  obtain ⟨rest, hr, eq⟩ := h
  cases rest; cases a; cases eq
  exact hr

end Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.Mixed
