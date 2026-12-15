module

public import Silmaril.Formats.Feather.V2.Decimal128.Mixed.Defs
import all Silmaril.Formats.Feather.V2.Decimal128.Mixed.Reader.Defs
import all Silmaril.Formats.Feather.V2.Decimal128.Reader.Defs
import all Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed.Reader.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Silmaril.Proofs.Formats.Feather.V2.Decimal128.Schema
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.Schema
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion.Tables

namespace Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed

open Silmaril.Formats.Arrow hiding Field
open Silmaril.Formats.Feather.V2.Decimal128.Mixed
open Temporal Temporal.Metadata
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
  | decimal h =>
    apply lift_entry (Decimal128.field wf h)
    intro tag t name nullable params ty eq
    cases eq
    have code : tag = 7 := by
      by_contra bad
      simp [Silmaril.Formats.Feather.V2.Decimal128.readType, bad] at ty
      contradiction
    subst tag
    simp [readKind, ty, bind, Except.bind, pure, Except.pure]
  | other h =>
    obtain ⟨_, addr, parsed⟩ := bind_ok (Duration.Mixed.entry wf h)
    obtain ⟨⟨tag, nullable, f⟩, header, checked⟩ := bind_ok parsed
    cases nullable <;> try contradiction
    cases Except.ok.inj checked
    apply lift_entry (pos := pos) (by rw [addr]; exact header)
    intro tag t name nullable pair ty eq
    obtain ⟨k, kind, made⟩ := bind_ok ty
    cases Except.ok.inj made
    cases eq
    have distinct : tag ≠ 7 := by
      rintro rfl
      contradiction
    simp [readKind, distinct, kind, bind, Except.bind, pure, Except.pure]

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

public theorem parameters_at {ipc : Limits} {s : KBytes} {t : Silmaril.Formats.Feather.V1.FBTable}
    {fs : List Field} (w : SchemaAt ipc s t fs) {i : Nat} {name : String}
    {params : Silmaril.Formats.Feather.V2.Decimal128.Parameters}
    (atPos : fs[i]? = some ⟨name, .decimal params⟩) :
    ∃ a : Silmaril.Formats.Feather.V2.Decimal128.FieldAt s (w.first + 4 * i) ⟨name, params⟩,
      a.width.getD 128 = 128 ∧ (1 ≤ a.precision ∧ a.precision ≤ 38) ∧
      params.precision.toInt = (a.precision : Int) ∧
      params.scale.toInt = Silmaril.Formats.Feather.V1.FlatBuffers.signedValue 4 a.scale := by
  obtain ⟨hi, eq⟩ := List.getElem?_eq_some_iff.mp atPos
  have h := w.fields.get (by simpa using hi) hi
  simp only [List.get_eq_getElem, List.getElem_range, eq] at h
  cases h with
  | decimal a => exact ⟨a, a.params.1, a.params.2.1, Decimal128.parameters_exact a⟩

end Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed
