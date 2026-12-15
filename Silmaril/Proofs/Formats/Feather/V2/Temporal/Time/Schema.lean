module

public import Silmaril.Formats.Feather.V2.Temporal.Time.Defs
import all Silmaril.Formats.Feather.V2.Temporal.Time.Reader.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata.Schema
import Silmaril.Formats.Arrow.Metadata.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.Time

open Silmaril.Formats.Arrow hiding Field
open Silmaril.Formats.Feather.V2.Temporal.Time
open Metadata

public theorem normalize_iff (unit bits : Option Nat) (u : TimeUnit) :
    normalize unit bits = .ok u ↔ unit.getD 1 = u.code ∧ bits.getD 32 = 8 * byteWidth u := by
  have code := SchemaReader.TimestampUnit.normalize_eq_ok_iff (some (unit.getD 1)) u
  simp only [Option.getD_some] at code
  rw [← code]
  unfold normalize
  cases SchemaReader.TimestampUnit.normalize (some (unit.getD 1)) with
  | error e => simp [bind, Except.bind]
  | ok v =>
    by_cases h : bits.getD 32 = 8 * byteWidth v <;>
      simp [bind, Except.bind, pure, Except.pure, h] <;> grind

variable {limits : Limits} {s : KBytes} {f : Field}

private theorem optional {t : Silmaril.Formats.Feather.V1.FBTable} {i width : Nat} {a : Option Nat}
    (h : OptionalWord s t i width a) :
    ∃ p, slot s (view t) i width = .ok p ∧ p.mapM (fun pos => uint s pos width) = .ok a := by
  cases h with
  | absent loc => exact ⟨none, at_slot loc, rfl⟩
  | stored loc val => exact ⟨_, at_slot loc, by simp [Option.mapM, word val]⟩

private theorem field {i : Nat} (wf : s.wf = true) (w : FieldAt s i f) :
    (do
      fieldWith s (← target s i) (readType s)
        (fun name nullable unit => (nullable, Field.mk name unit))) =
      .ok (true, f) := by
  obtain ⟨_, pu, hu⟩ := optional w.unitSlot
  obtain ⟨_, pb, hb⟩ := optional w.widthSlot
  have unit := (normalize_iff w.unit w.bits f.unit).mpr ⟨w.unitEq, w.widthEq⟩
  have ty : readType s 9 (view w.payload) = .ok f.unit := by
    simp [readType, shape w.typeShape, pu, hu, pb, hb, unit, bind, Except.bind]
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

end Silmaril.Proofs.Formats.Feather.V2.Temporal.Time
