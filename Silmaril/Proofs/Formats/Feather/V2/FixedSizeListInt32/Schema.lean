module

public import Silmaril.Formats.Feather.V2.FixedSizeListInt32.Defs
import all Silmaril.Formats.Feather.V2.FixedSizeListInt32.Reader.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata.Schema
import all Silmaril.Proofs.Formats.Feather.V2.ListInt32.Schema

namespace Silmaril.Proofs.Formats.Feather.V2.FixedSizeListInt32

open Silmaril.Formats.Arrow hiding Field
open Silmaril.Formats.Feather.V2.FixedSizeListInt32
open Temporal.Metadata

variable {limits : Limits} {s : KBytes} {f : Field}

private theorem parent {i : Nat} (wf : s.wf = true) (w : FieldAt s i f) :
    nested s w.field.start = .ok f := by
  have inside := w.layout.objectBounds.2
  simp [nested, layout wf w.layout, shape w.shape, string, text w.text, w.nameEq,
    boolean (b := true) w.nullable inside, number w.typeTag inside, link w.typeRef,
    layout wf w.typeLayout, shape w.typeShape, number w.width w.typeLayout.objectBounds.2,
    absent w.dictionary, elements w.children, forward w.child.link, ListInt32.child wf w.child,
    empty w.custom, require, bind, Except.bind, pure, Except.pure]

public theorem schema_eq (h : SchemaBytes limits s f) :
    readSchema limits s = if f.listSize < 2^31 then .ok f else .error (.malformed .flatbuffer) := by
  obtain ⟨msg, ⟨w⟩⟩ := h
  rw [readSchema, message_at msg (by decide)]
  simp [schemaWith, schemaFields, shape w.shape, number w.endian msg.layout.objectBounds.2,
    elements w.vector, Nat.min_eq_left w.budget, empty w.custom, empty w.features,
    forward w.field.link, parent msg.header.source w.field, bind, Except.bind, pure, Except.pure]
  rfl

end Silmaril.Proofs.Formats.Feather.V2.FixedSizeListInt32
