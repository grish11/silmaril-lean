module

public import Silmaril.Formats.Feather.V2.RunEndInt32.Defs
import all Silmaril.Formats.Feather.V2.RunEndInt32.Reader.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Silmaril.Proofs.Formats.Feather.V2.DenseUnionInt32.Schema
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata.Schema

namespace Silmaril.Proofs.Formats.Feather.V2.RunEndInt32

open Silmaril.Formats.Arrow hiding Field
open Silmaril.Formats.Feather.V2.RunEndInt32
open Temporal.Metadata

variable {limits : Limits} {s : KBytes} {f : Field}

private theorem parent {i : Nat} (wf : s.wf = true) (w : FieldAt s i f) :
    nested s w.parent.field.start = .ok f := by
  have inside := w.parent.layout.objectBounds.2
  simp [nested, layout wf w.parent.layout, shape w.parent.shape, string, text w.parent.text,
    w.parent.nameEq, boolean (b := true) w.parent.nullable inside, number w.parent.typeTag inside,
    link w.parent.typeRef, layout wf w.parent.typeLayout, absent w.parent.dictionary,
    elements w.parent.children, empty w.parent.custom, shape w.shape,
    forward w.ends.link, forward w.values.link, DenseUnionInt32.child wf w.ends, DenseUnionInt32.child wf w.values,
    require, bind, Except.bind, pure, Except.pure]

public theorem schema_eq (h : SchemaBytes limits s f) :
    readSchema limits s = .ok f := by
  obtain ⟨msg, ⟨w⟩⟩ := h
  rw [readSchema, message_at msg (by decide)]
  simp [schemaWith, schemaFields, shape w.shape, number w.endian msg.layout.objectBounds.2,
    elements w.vector, Nat.min_eq_left w.budget, empty w.custom, empty w.features,
    forward w.field.parent.link, parent msg.header.source w.field, bind, Except.bind, pure, Except.pure]

end Silmaril.Proofs.Formats.Feather.V2.RunEndInt32
