module

public import Silmaril.Formats.Feather.V2.ByteView.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata.Schema
import Silmaril.Formats.Arrow.BinaryView.Schema.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.ByteView

open Silmaril.Formats.Arrow hiding Field
open Silmaril.Formats.Feather.V2.ByteView
open BinaryView.Schema (Field)
open Temporal.Metadata

variable {ipc : Limits} {s : KBytes} {f : Field}

private theorem leaf {t : Silmaril.Formats.Feather.V1.FBTable}
    (wf : s.wf = true) (w : SchemaAt ipc s t f) :
    fieldWith s w.field.field.start viewFieldKind Field.mk = .ok f := by
  have inside := w.field.layout.objectBounds.2
  have nz : f.kind.tag ≠ 0 := by cases f.kind <;> decide
  have ty := (BinaryView.Schema.kind_ofTag_iff f.kind.tag f.kind).mpr rfl
  have noChild : Silmaril.Formats.Feather.V2.Temporal.Metadata.EmptyVector s w.field.field 5 4 :=
    ⟨_, w.field.children.1⟩
  simp [fieldWith, layout wf w.field.layout, shape w.field.shape, string, text w.field.text,
    w.field.nameEq, boolean w.field.nullable inside, number w.field.typeTag inside, nz,
    link w.field.typeRef, layout wf w.field.typeLayout, viewFieldKind, ty, shape w.empty,
    absent w.field.dictionary, empty noChild, empty w.field.custom,
    check, require, bind, Except.bind, pure, Except.pure]

public theorem schema_eq (h : SchemaBytes ipc s f) :
    BinaryView.Schema.readMessage ipc s = .ok f := by
  obtain ⟨msg, ⟨w⟩⟩ := h
  simp [BinaryView.Schema.readMessage, message_at msg (by decide), schemaWith, schemaFields,
    shape w.shape, number w.endian msg.layout.objectBounds.2, elements w.vector,
    Nat.not_lt.mpr w.budget, empty w.custom, empty w.features, forward w.field.link,
    leaf msg.header.source w, Except.mapError, bind, Except.bind, pure, Except.pure]

end Silmaril.Proofs.Formats.Feather.V2.ByteView
