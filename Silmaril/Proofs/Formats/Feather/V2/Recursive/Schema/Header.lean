module

public import Silmaril.Formats.Feather.V2.Recursive.Schema.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata.Schema

namespace Silmaril.Proofs.Formats.Feather.V2.Recursive.Schema

open Silmaril.Formats.Arrow
open RecursiveSchema.Wire
open Silmaril.Formats.Feather.V1 (FBTable)
open Silmaril.Formats.Feather.V2.Recursive.Schema
open Temporal.Metadata

variable {s : KBytes} {t p : FBTable}

public theorem offset_eq {i pos : Nat} (w : Silmaril.Formats.Feather.V1.FlatBuffers.UOffset s i pos) :
    fieldOffset s i = .ok pos := by
  exact forward w

private theorem kind_eq {k : Kind} (h : PayloadAt s p k) (inside : p.stop ≤ s.len) :
    readKind id none none s k.tag (view p) = .ok ⟨k, .native k⟩ := by
  cases h with
  | int32 slots width signed | int64 slots width signed =>
    simp [readKind, Kind.tag, Binary.typeTag, checkSignedInteger, shape slots, number width inside,
      boolean (b := true) signed inside, check, bind, Except.bind, pure, Except.pure]
  | list slots | struct slots =>
    simp [readKind, Kind.tag, Binary.typeTag, shape slots.le, bind, Except.bind, pure, Except.pure]

public theorem header_eq {h : FieldHeader} (wf : s.wf = true) (w : HeaderAt s t p h) :
    fieldHeader s t.start = .ok h := by
  have inside := w.layout.objectBounds.2
  have nz : h.kind.tag ≠ 0 := by cases h.kind <;> decide
  have pre : fieldPrefix s t.start = .ok (view t, h.name, h.nullable, h.kind.tag) := by
    simp [fieldPrefix, layout wf w.layout, shape w.shape, text w.name, boolean w.nullable inside,
      number w.tag inside, nz, check, bind, Except.bind, pure, Except.pure]
  unfold fieldHeader fieldHeaderFor taggedFieldHeader
  split
  · simp_all
  · rename_i value name nullable tag eq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := (by simpa using eq.symm.trans pre :
      value = view t ∧ name = h.name ∧ nullable = h.nullable ∧ tag = h.kind.tag)
    simp [link w.typeRef, require, layout wf w.typeLayout, kind_eq w.payload w.typeLayout.objectBounds.2,
      absent w.dictionary, elements w.children, empty w.custom, bind, Except.bind, pure, Except.pure,
      Except.map]

public theorem arity_error {h : FieldHeader} (wf : s.wf = true) (w : HeaderAt s t p h)
    (bad : RecursiveSchema.validArity h.kind h.childrenCount = false) (depth budget : Nat) :
    RecursiveSchema.readFieldAt s (depth + 1) t.start (budget + 1) =
      .error (.arity t.start h.kind h.childrenCount) := by
  have read : RecursiveSchema.SchemaKind.header (K := Kind) s t.start = .ok h := header_eq wf w
  have reject : RecursiveSchema.SchemaKind.arity h.kind h.childrenCount = false := bad
  simp [RecursiveSchema.readFieldAt, RecursiveSchema.readFieldAtFor, read, reject, Except.mapError,
    bind, Except.bind, throw]
  rfl

public theorem root_eq {ipc : Limits} {schema : RecursiveSchema.Schema} {depth used : Nat}
    (msg : Silmaril.Formats.Feather.V2.Temporal.Metadata.MessageAt ipc s 1 0)
    (w : SchemaAt s msg.payload schema depth used) :
    rootFields ipc s = .ok (w.first, schema.fields.length) := by
  simp [rootFields, message_at msg (by decide), shape w.shape, number w.endian msg.layout.objectBounds.2,
    empty w.custom, empty w.features, elements w.vector, bind, Except.bind]

end Silmaril.Proofs.Formats.Feather.V2.Recursive.Schema
