module

public import Silmaril.Formats.Feather.Lattice.Lossless.Temporal.MixedDay.Thms
public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Dispatch.File.Thms
import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Reader.Thms

namespace Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Temporal.MixedDay.Dispatch

open Silmaril.Formats Silmaril.Formats.Feather Silmaril.Formats.Feather.Lattice.Lossless
open Silmaril.Formats.Feather.Lattice.Lossless.Temporal (rowCount)
open Silmaril.Formats.Feather.Lattice.Lossless.Temporal.MixedDay
open V2.Temporal.MixedDay.Dispatch (Limits)
open V2.Temporal.MixedDay.Dispatch.File (FileAt SourcesFit)
open Arrow.MixedFlat.Timestamp (Stream)
open V1.Physical (PhysicalColumn)

variable {limits : Limits} {input : KBytes} {schema : Arrow.SchemaReader.Schema} {storage : Stream}

-- The original plain body or the independently repacked compressed
-- buffers carry the same ordered column relation. Binding is functional.
public theorem representable (w : FileAt limits input schema storage) :
    (∃! obs, Represents schema storage obs) ↔ ∀ f ∈ schema.fields, f.nullable = true := by
  apply representable_columns w.index.binding
  intro b mem
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
  obtain ⟨c, _, rec⟩ := w.records.get (w.records.length_eq.symm ▸ hj) hj
  have fields := (V2.Temporal.MixedDay.Reader.bindings (i := 0)).mpr w.index.binding
  cases c <;> obtain ⟨r⟩ := rec
  all_goals
    have bound := (V2.Temporal.MixedDay.Reader.bindings (i := 0)).mpr r.binding
    have eq : storage.fields = r.fields := Except.ok.inj (fields.symm.trans bound)
    erw [r.rows, eq]
    exact ⟨_, _, r.columns⟩

public theorem agreement {a : KBytes} {framing : V1.LegacyFraming a} {table : V1.Table}
    {cells : List V1.Physical.Cells} {cs : List PhysicalColumn}
    (v1 : V1.Physical.Wire framing table cells cs)
    (w : FileAt limits input schema storage) (fits : SourcesFit limits input schema w.blocks)
    (nullable : ∀ f ∈ schema.fields, f.nullable = true) :
    let x := Ordered.ofColumns table.numRows cs (Ordered.wire_aligned v1)
    Ordered.relation (Relational.kbytesOctets a) x ∧
      V1.Physical.readFile framing = .ok (Ordered.toColumns x) ∧
      V2.Temporal.MixedDay.Dispatch.File.read limits input = .ok ⟨schema, storage⟩ ∧
      ∃! y, Represents schema storage y ∧
        (x = y ↔ table.numRows = rowCount storage ∧ Columns schema storage cs) := by
  obtain ⟨rel, _, _, legacy, _⟩ := Ordered.of_wire v1
  obtain ⟨y, rep, unique⟩ := (representable w).mpr nullable
  refine ⟨rel, legacy, V2.Temporal.MixedDay.Dispatch.File.read_iff.mpr ⟨w, fits⟩,
    y, ⟨rep, ?_⟩, fun _ h => unique _ h.1⟩
  rw [← represents_iff (Ordered.wire_aligned v1)]
  exact ⟨fun eq => eq.symm ▸ rep, fun h => unique _ h⟩

public theorem same_iff {other : Arrow.SchemaReader.Schema} {more : Stream} {x y : Ordered.Observation}
    (a : Represents other more x) (b : Represents schema storage y)
    (w : FileAt limits input schema storage) (nullable : ∀ f ∈ schema.fields, f.nullable = true) :
    x = y ↔ rowCount more = rowCount storage ∧ Columns schema storage (Ordered.toColumns x) := by
  obtain ⟨cols, _, aligned, rfl⟩ := a
  rw [Ordered.toColumns_ofColumns, ← represents_iff aligned]
  obtain ⟨_, _, unique⟩ := (representable w).mpr nullable
  exact ⟨fun eq => eq.symm ▸ b, fun h => (unique _ h).trans (unique _ b).symm⟩

end Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Temporal.MixedDay.Dispatch
