module

public import Silmaril.Formats.Feather.V2.Decimal128.Defs
import all Silmaril.Formats.Feather.V2.Decimal128.Reader.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata.Schema
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.Schema
import Silmaril.Proofs.Formats.Feather.V1.FlatBuffers

namespace Silmaril.Proofs.Formats.Feather.V2.Decimal128

open Silmaril.Formats.Arrow hiding Field
open Silmaril.Formats.Feather.V2.Decimal128
open Temporal Temporal.Metadata

public theorem normalize_iff (p scale : Nat) (width : Option Nat) (params : Parameters) :
    normalize p scale width = .ok params ↔ ParametersAt p scale width params := by
  unfold normalize ParametersAt
  by_cases bits : width.getD 128 = 128
  · by_cases h : 1 ≤ p ∧ p ≤ 38 <;> simp [bits, h, eq_comm]
  · simp [bits]

private theorem scalar_bound {s : KBytes} {t : Silmaril.Formats.Feather.V1.FBTable} {i n : Nat}
    (h : Silmaril.Formats.Feather.V1.FlatBuffers.ScalarField s t i 4 n) : n < 2^32 := by
  cases h with
  | default => decide
  | stored => exact V1.FlatBuffers.read_lt _ _ 4

public theorem parameters_exact {s : KBytes} {i : Nat} {f : Field} (w : FieldAt s i f) :
    f.params.precision.toInt = (w.precision : Int) ∧
      f.params.scale.toInt = Silmaril.Formats.Feather.V1.FlatBuffers.signedValue 4 w.scale := by
  obtain ⟨_, ⟨_, precision⟩, params⟩ := w.params
  have scale := scalar_bound w.scaleSlot
  rw [params]
  simp only [Int32.toInt_ofNat', Int.bmod, Int32.size, Silmaril.Formats.Feather.V1.FlatBuffers.signedValue]
  omega

variable {limits : Limits} {s : KBytes} {f : Field}

private theorem field {i : Nat} (wf : s.wf = true) (w : FieldAt s i f) :
    (do
      fieldWith s (← target s i) (readType s)
        (fun name nullable params => (nullable, Field.mk name params))) =
      .ok (true, f) := by
  obtain ⟨_, pos, width⟩ := Time.optional w.widthSlot
  have params := (normalize_iff ..).mpr w.params
  have bound := w.typeLayout.objectBounds.2
  have ty : readType s 7 (view w.payload) = .ok f.params := by
    simp [readType, shape w.typeShape, number w.precisionSlot bound, number w.scaleSlot bound,
      pos, width, params, bind, Except.bind]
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

end Silmaril.Proofs.Formats.Feather.V2.Decimal128
