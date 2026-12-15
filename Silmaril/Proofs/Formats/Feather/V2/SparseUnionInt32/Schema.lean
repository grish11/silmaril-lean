module

public import Silmaril.Formats.Feather.V2.SparseUnionInt32.Defs
import all Silmaril.Formats.Feather.V2.SparseUnionInt32.Reader.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Silmaril.Proofs.Formats.Feather.V2.DenseUnionInt32.Schema
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata.Schema

namespace Silmaril.Proofs.Formats.Feather.V2.SparseUnionInt32

open Silmaril.Formats.Arrow hiding Field
open Silmaril.Formats.Feather.V2.SparseUnionInt32
open Temporal.Metadata

variable {limits : Limits} {s : KBytes} {f : Field}

private theorem codes_eq {ty : Silmaril.Formats.Feather.V1.FBTable} {a b : Nat} (w : CodesAt s ty a b) :
    codes s (view ty) = .ok (a, b) := by
  cases w with
  | ordinal h =>
    have ids : Silmaril.Formats.Feather.V2.Temporal.Metadata.VectorAt s ty 1 4 4 0 0 :=
      ⟨.absent (.absent h), .inl rfl⟩
    simp [codes, elements ids, bind, Except.bind, pure, Except.pure]
  | explicit ids left right =>
    simp [codes, elements ids, word left, word right, bind, Except.bind, pure, Except.pure]

private theorem parent {i : Nat} (wf : s.wf = true) (w : FieldAt s i f) :
    nested s w.parent.field.start = .ok f := by
  have inside := w.parent.layout.objectBounds.2
  simp [nested, layout wf w.parent.layout, shape w.parent.shape, string, text w.parent.text,
    w.parent.nameEq, boolean (b := true) w.parent.nullable inside, number w.parent.typeTag inside,
    link w.parent.typeRef, layout wf w.parent.typeLayout, absent w.parent.dictionary,
    elements w.parent.children, empty w.parent.custom, shape w.shape,
    number w.mode w.parent.typeLayout.objectBounds.2, codes_eq w.ids,
    forward w.left.link, forward w.right.link, DenseUnionInt32.child wf w.left, DenseUnionInt32.child wf w.right, w.valid,
    require, bind, Except.bind, pure, Except.pure]

public theorem schema_eq (h : SchemaBytes limits s f) :
    readSchema limits s = .ok f := by
  obtain ⟨msg, ⟨w⟩⟩ := h
  rw [readSchema, message_at msg (by decide)]
  simp [schemaWith, schemaFields, shape w.shape, number w.endian msg.layout.objectBounds.2,
    elements w.vector, Nat.min_eq_left w.budget, empty w.custom, empty w.features,
    forward w.field.parent.link, parent msg.header.source w.field, bind, Except.bind, pure, Except.pure]

end Silmaril.Proofs.Formats.Feather.V2.SparseUnionInt32
