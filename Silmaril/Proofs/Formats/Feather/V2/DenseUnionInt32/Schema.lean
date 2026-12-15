module

public import Silmaril.Formats.Feather.V2.DenseUnionInt32.Defs
import all Silmaril.Formats.Feather.V2.DenseUnionInt32.Reader.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata.Schema

namespace Silmaril.Proofs.Formats.Feather.V2.DenseUnionInt32

open Silmaril.Formats.Arrow hiding Field
open Silmaril.Formats.Feather.V2.DenseUnionInt32
open Temporal.Metadata

variable {limits : Limits} {s : KBytes} {f : Field}

private theorem child {i : Nat} {name : String} {optional : Bool} (wf : s.wf = true)
    (h : Silmaril.Formats.Feather.V2.Temporal.Metadata.FieldAt s i ⟨name, optional, .primitive .int32⟩) :
    field s h.field.start = .ok ⟨name, optional, .int32⟩ := by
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
    nested s w.parent.field.start = .ok f := by
  have inside := w.parent.layout.objectBounds.2
  simp [nested, layout wf w.parent.layout, shape w.parent.shape, string, text w.parent.text,
    w.parent.nameEq, boolean (b := true) w.parent.nullable inside, number w.parent.typeTag inside,
    link w.parent.typeRef, layout wf w.parent.typeLayout, absent w.parent.dictionary,
    elements w.parent.children, empty w.parent.custom, shape w.shape,
    number w.mode w.parent.typeLayout.objectBounds.2, elements w.ids, word w.leftId, word w.rightId,
    forward w.left.link, forward w.right.link, child wf w.left, child wf w.right, w.valid,
    require, bind, Except.bind, pure, Except.pure]

public theorem schema_eq (h : SchemaBytes limits s f) :
    readSchema limits s = .ok f := by
  obtain ⟨msg, ⟨w⟩⟩ := h
  rw [readSchema, message_at msg (by decide)]
  simp [schemaWith, schemaFields, shape w.shape, number w.endian msg.layout.objectBounds.2,
    elements w.vector, Nat.min_eq_left w.budget, empty w.custom, empty w.features,
    forward w.field.parent.link, parent msg.header.source w.field, bind, Except.bind, pure, Except.pure]

end Silmaril.Proofs.Formats.Feather.V2.DenseUnionInt32
