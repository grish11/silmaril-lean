module

public import Silmaril.Formats.Feather.V2.Temporal.Duration.Defs
import all Silmaril.Formats.Feather.V2.Temporal.Duration.Reader.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata.Schema
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.Schema
import Silmaril.Formats.Arrow.Metadata.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.Duration

open Silmaril.Formats.Arrow hiding Field
open Silmaril.Formats.Feather.V2.Temporal.Duration
open Metadata

public theorem normalize_iff (unit : Option Nat) (u : TimeUnit) :
    normalize unit = .ok u ↔ unit.getD 1 = u.code :=
  SchemaReader.TimestampUnit.normalize_eq_ok_iff (some (unit.getD 1)) u

variable {limits : Limits} {s : KBytes} {f : Field}

private theorem field {i : Nat} (wf : s.wf = true) (w : FieldAt s i f) :
    (do
      fieldWith s (← target s i) (readType s)
        (fun name nullable unit => (nullable, Field.mk name unit))) =
      .ok (true, f) := by
  obtain ⟨_, pu, hu⟩ := Time.optional w.unitSlot
  have unit := (normalize_iff w.unit f.unit).mpr w.unitEq
  have ty : readType s 18 (view w.payload) = .ok f.unit := by
    simp [readType, shape w.typeShape, pu, hu, unit, bind, Except.bind]
  have inside := w.layout.objectBounds.2
  simp [forward w.link, fieldWith, layout wf w.layout, shape w.shape, string, text w.text, w.nameEq,
    boolean (b := true) w.nullable inside, number w.typeTag inside, link w.typeRef,
    layout wf w.typeLayout, ty, absent w.dictionary, empty w.children, empty w.custom,
    check, require, bind, Except.bind, pure, Except.pure]

public theorem read_schema (h : SchemaMessage limits s f) : readSchema limits s = .ok f := by
  obtain ⟨msg, ⟨w⟩⟩ := h
  rw [readSchema, message_at msg (by decide)]
  have read := field msg.header.source w.field
  simp only [forward w.field.link, bind, Except.bind] at read
  simp [readField, schemaFields, shape w.shape, number w.endian msg.layout.objectBounds.2,
    elements w.vector, Nat.not_lt.mpr w.budget, empty w.custom, empty w.features, forward w.field.link, read,
    bind, Except.bind, pure, Except.pure]

end Silmaril.Proofs.Formats.Feather.V2.Temporal.Duration
