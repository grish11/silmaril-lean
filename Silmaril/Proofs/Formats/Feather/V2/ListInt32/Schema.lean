module

public import Silmaril.Formats.Feather.V2.ListInt32.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata.Schema

namespace Silmaril.Proofs.Formats.Feather.V2.ListInt32

open Silmaril.Formats.Arrow Silmaril.Formats.Feather.V2.ListInt32
open Temporal.Metadata

variable {limits : Limits} {s : KBytes} {f : Silmaril.Formats.Arrow.ListInt32.Field}

private theorem child {i : Nat} {name : String} (wf : s.wf = true)
    (h : Silmaril.Formats.Feather.V2.Temporal.Metadata.FieldAt s i ⟨name, true, .primitive .int32⟩) :
    field s h.field.start = .ok ⟨name, true, .int32⟩ := by
  have ty : h.tag = 2 ∧ primitiveFieldType s h.tag (view h.payload) = .ok .int32 := by
    have k := h.kind
    generalize h.tag = tag at k ⊢
    cases k with
    | int32 slots width signed =>
      have inside := h.typeLayout.objectBounds.2
      simp [primitiveFieldType, checkSignedInteger, shape slots, number width inside,
        boolean (b := true) signed inside, check, bind, Except.bind, pure, Except.pure]
  have inside := h.layout.objectBounds.2
  simp [field, fieldWith, layout wf h.layout, shape h.shape, string, text h.label, h.nameEq,
    boolean h.nullable inside, number h.typeTag inside, show h.tag ≠ 0 by omega, link h.typeRef,
    layout wf h.typeLayout, ty.2, absent h.dictionary, empty h.children, empty h.custom,
    check, require, bind, Except.bind, pure, Except.pure]

private theorem parent {i : Nat} (wf : s.wf = true) (w : FieldAt s i f) :
    listInt32Field true s w.field.start = .ok f := by
  have inside := w.layout.objectBounds.2
  simp [listInt32Field, layout wf w.layout, shape w.shape, string, text w.text, w.nameEq,
    boolean (b := true) w.nullable inside, number w.typeTag inside, link w.typeRef,
    layout wf w.typeLayout, shape w.typeShape.le, absent w.dictionary, elements w.children,
    forward w.child.link, child wf w.child, empty w.custom, require, bind, Except.bind, pure, Except.pure]

public theorem read_schema (h : SchemaMessage limits s f) :
    Silmaril.Formats.Arrow.ListInt32.readSchema limits s = .ok f := by
  obtain ⟨msg, ⟨w⟩⟩ := h
  rw [Silmaril.Formats.Arrow.ListInt32.readSchema, Silmaril.Formats.Arrow.ListInt32.readSchemaFor,
    message_at msg (by decide)]
  simp [schemaWith, schemaFields, shape w.shape, number w.endian msg.layout.objectBounds.2,
    elements w.vector, Nat.min_eq_left w.budget, empty w.custom, empty w.features,
    forward w.field.link, parent msg.header.source w.field, bind, Except.bind, pure, Except.pure]

end Silmaril.Proofs.Formats.Feather.V2.ListInt32
