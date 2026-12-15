module

public import Silmaril.Formats.Feather.V2.Temporal.Time.Mixed.Defs
import all Silmaril.Formats.Feather.V2.Temporal.Time.Mixed.Reader.Defs
import all Silmaril.Formats.Feather.V2.Temporal.Time.Reader.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.Schema
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata.Date64.Mixed.Schema
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion.Tables

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.Mixed

open Silmaril.Formats.Arrow hiding Field
open Silmaril.Formats.Feather.V2.Temporal.Time.Mixed
open Metadata
open Inversion (bind_ok)

variable {s : KBytes} {pos : Nat} {f : Field}

/-- Change only the union interpreter. The same field header, name,
nullability and ancillary checks are used by both prior parsers. -/
private theorem lift_entry {α β : Type} {parse : Nat → Table → Except Silmaril.Formats.Arrow.Error α}
    {make : String → Bool → α → β} {x : β}
    (h : (do fieldWith s (← target s pos) parse make) = .ok x)
    (lift : ∀ tag t name nullable value, parse tag t = .ok value → make name nullable value = x →
      nullable = true ∧ name = f.name ∧ readKind s tag t = .ok f.kind) :
    (do readField s (← target s pos)) = .ok f := by
  obtain ⟨_, offset, h⟩ := bind_ok h
  obtain ⟨_, ft, h⟩ := bind_ok h
  obtain ⟨⟨⟩, slots, h⟩ := bind_ok h
  obtain ⟨_, label, h⟩ := bind_ok h
  obtain ⟨_, nullable, h⟩ := bind_ok h
  obtain ⟨_, tag, h⟩ := bind_ok h
  obtain ⟨⟨⟩, nonzero, h⟩ := bind_ok h
  obtain ⟨_, ref, h⟩ := bind_ok h
  obtain ⟨_, addr, h⟩ := bind_ok h
  obtain ⟨_, pt, h⟩ := bind_ok h
  obtain ⟨_, ty, h⟩ := bind_ok h
  obtain ⟨⟨⟩, dict, h⟩ := bind_ok h
  obtain ⟨⟨⟩, children, h⟩ := bind_ok h
  obtain ⟨⟨⟩, custom, h⟩ := bind_ok h
  obtain ⟨isNull, name, kind⟩ := lift _ _ _ _ _ ty (Except.ok.inj h)
  simp only [offset, readField, fieldWith, ft, slots, label, nullable, tag, nonzero, ref, addr, pt,
    kind, dict, children, custom, isNull, name, bind, Except.bind, pure, Except.pure]
  rfl

private theorem entry (wf : s.wf = true) (w : FieldAt s pos f) :
    (do readField s (← target s pos)) = .ok f := by
  cases w with
  | time h =>
    apply lift_entry (Time.field wf h)
    intro tag t name nullable u ty eq
    cases eq
    have nine : tag = 9 := by
      by_contra bad
      simp [Silmaril.Formats.Feather.V2.Temporal.Time.readType, bad] at ty
      contradiction
    subst tag
    simp [readKind, ty, bind, Except.bind, pure, Except.pure]
  | other h =>
    apply lift_entry (Metadata.Date64.Mixed.entry wf h)
    intro tag t name nullable other ty eq
    cases eq
    have notTime : tag ≠ 9 := by
      rintro rfl
      contradiction
    simp [readKind, notTime, ty, bind, Except.bind, pure, Except.pure]

public theorem read_schema {ipc : Limits} {fs : List Field} (w : SchemaMessage ipc s fs) :
    readSchema ipc s = .ok fs := by
  obtain ⟨msg, ⟨w⟩⟩ := w
  rw [readSchema, message_at msg (by decide)]
  have fields := map_entries w.fields (fun i => do readField s (← target s (w.first + 4 * i)))
    (fun _ _ h => entry msg.header.source h)
  simp only [bind, Except.bind] at fields
  simp [readFields, schemaWith, schemaFields, shape w.shape, number w.endian msg.layout.objectBounds.2,
    elements w.vector, Nat.not_lt.mpr w.budget, empty w.custom, empty w.features, fields,
    bind, Except.bind, pure, Except.pure]

end Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.Mixed
