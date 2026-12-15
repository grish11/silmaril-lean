module

public import Silmaril.Formats.Feather.Lattice.Lossless.ByteView.Mixed.Defs
import Silmaril.Formats.Feather.V2.ByteView.Mixed.File.Thms
import Silmaril.Semantics.Relational.Scan.Thms

namespace Silmaril.Proofs.Formats.Feather.Lattice.Lossless.ByteView.Mixed

open Silmaril.Relational
open Silmaril.Formats
open Silmaril.Formats.Feather
open Silmaril.Formats.Arrow.MixedFlat
open Silmaril.Formats.Feather.Lattice.Lossless.ByteView.Mixed
open V2.ByteView.Mixed.File (rows)
open V2.ByteView.Mixed.File (IndexAt Ordered Framed)

private theorem integers (b d : KBytes) (ns : List Nat) (xs : Arrow.Column)
    (h : Arrow.Body.CellsWire (.int32 b d) ns xs) :
    Faithful (.primitive .int32) (Events.cells (.primitive xs)) := by
  induction ns generalizing xs with
  | nil => cases xs <;> simp_all [Arrow.Body.CellsWire, Faithful, Events.cells]
  | cons n ns ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨⟨valid, _, word, _, rfl⟩, tail⟩ := h
      have rest := ih xs tail
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · cases valid <;> rfl
      · exact rest y hy

private theorem group {lim : Arrow.BinaryView.Column.Limits} {b : KBytes} {n : Nat}
    {g : Group n} {c : Column} (h : V2.ByteView.Mixed.GroupAt lim b g c) :
    Faithful g.field.kind (Events.cells c) := by
  unfold V2.ByteView.Mixed.GroupAt at h
  split at h
  · rw [show g.field.kind = .primitive .int32 by assumption]
    exact integers _ _ _ _ h.2.2.1
  · rw [show g.field.kind = .view .binary by assumption]
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    cases y <;> rfl
  · rw [show g.field.kind = .view .utf8 by assumption]
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    cases y <;> rfl
  · contradiction

variable {limits : Limits} {input : KBytes} {ix : File.Index input} {rs : List Observed}
  {es : List (Events.Batch (Events.schema ix.footer.fields))}

public theorem faithful (h : Admitted limits ix rs es) (e : Events.Batch (Events.schema ix.footer.fields))
    (he : e ∈ es) (i : Fin ix.footer.fields.length) :
    Faithful ix.footer.fields[i].kind (e.values i) := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  have hj' : j < rs.length := h.2.2.length_eq.symm ▸ hj
  have eq := (h.2.2.get hj' hj).2.2 i
  have block := h.2.1.1.get (h.2.1.1.length_eq.symm ▸ hj') hj'
  obtain ⟨_, w, _, _, cols⟩ := block
  have hi : i.val < rs[j].columns.length := (h.2.2.get hj' hj).2.1.symm ▸ i.isLt
  obtain ⟨field, values⟩ := cols.get (cols.length_eq.symm ▸ hi) hi
  simp only [List.get_eq_getElem, List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq, Prod.mk.injEq] at eq
  have good := group values
  rw [← field] at good
  simp only [List.get_eq_getElem] at good
  rw [eq.1, eq.2] at good
  exact good

public theorem admitted (w : IndexAt limits.observation.ipc ix) (h : Ordered limits ix rs) :
    ∃ es, Admitted limits ix rs es := by
  obtain ⟨es, _, a⟩ := V2.ByteView.Mixed.File.whole w h
  exact ⟨es, ⟨w⟩, h, a⟩

public theorem read (h : Admitted limits ix rs es) :
    File.Events.read limits input = .ok ⟨Events.schema ix.footer.fields, ⟨es, .eos⟩⟩ ∧
    es.map (·.rowCount) = rs.map Observed.rowCount := by
  obtain ⟨⟨w⟩, order, a⟩ := h
  have frames : ∀ b ∈ ix.footer.blocks, Framed limits input ix.footer.fields b := by
    intro b hb
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    obtain ⟨size, fr, _⟩ := order.1.get hj (order.1.length_eq ▸ hj)
    exact ⟨size, ⟨fr⟩⟩
  exact ⟨(V2.ByteView.Mixed.File.whole_iff w frames _).mpr ⟨rs, es, order, a, rfl⟩,
    V2.ByteView.Mixed.File.cuts a⟩

public theorem eager_eq (h : Admitted limits ix rs es) (ns : List Nat) :
    eager limits input ns = .ok ((check (Events.schema ix.footer.fields) ns).map (project es)) := by
  rw [eager, (read h).1]
  rfl

public theorem eager_iff (w : IndexAt limits.observation.ipc ix)
    (fr : ∀ b ∈ ix.footer.blocks, Framed limits input ix.footer.fields b)
    (ns : List Nat) (out : Option Observation) :
    eager limits input ns = .ok out ↔ ∃ rs es, Admitted limits ix rs es ∧
      (check (Events.schema ix.footer.fields) ns).map (project es) = out := by
  constructor
  · intro h
    cases eq : File.Events.read limits input with
    | error cause => simp [eager, eq, Except.map] at h
    | ok src =>
      obtain ⟨rs, es, order, a, rfl⟩ := (V2.ByteView.Mixed.File.whole_iff w fr _).mp eq
      have good : Admitted limits ix rs es := ⟨⟨w⟩, order, a⟩
      exact ⟨rs, es, good, Except.ok.inj ((eager_eq good ns).symm.trans h)⟩
  · rintro ⟨rs, es, h, rfl⟩
    exact eager_eq h ns

end Silmaril.Proofs.Formats.Feather.Lattice.Lossless.ByteView.Mixed
