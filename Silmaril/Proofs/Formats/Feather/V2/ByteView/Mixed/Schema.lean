module

public import Silmaril.Formats.Feather.V2.ByteView.Mixed.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata.Schema
import Silmaril.Formats.Arrow.BinaryView.Schema.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.ByteView.Mixed

open Silmaril.Formats.Arrow
open Silmaril.Formats.Feather.V2.ByteView.Mixed
open Temporal.Metadata

variable {ipc : Limits} {s : KBytes} {fs : List MixedFlat.Field}

private theorem kind {t : Silmaril.Formats.Feather.V1.FBTable} {tag : Nat} {k : MixedFlat.Kind}
    (w : KindAt s t tag k) (inside : t.stop ≤ s.len) :
    tag ≠ 0 ∧ mixedFieldKind s tag (view t) = .ok k := by
  cases w with
  | int32 ty =>
    cases ty with
    | int32 slots width signed =>
      simp [mixedFieldKind, primitiveFieldType, checkSignedInteger, shape slots, number width inside,
        boolean (b := true) signed inside, check, bind, Except.bind, pure, Except.pure]
  | view k emptyTable =>
    have ty := (BinaryView.Schema.kind_ofTag_iff k.tag k).mpr rfl
    have yes : (k.tag == 23 || k.tag == 24) = true := by cases k <;> decide
    have nz : k.tag ≠ 0 := by cases k <;> decide
    simp [mixedFieldKind, yes, nz, viewFieldKind, ty, shape emptyTable, bind, Except.bind,
      pure, Except.pure]

private theorem leaf {pos : Nat} {f : MixedFlat.Field} (wf : s.wf = true) (w : FieldAt s pos f) :
    (do fieldWith s (← target s pos) (mixedFieldKind s) MixedFlat.Field.mk) = .ok f := by
  obtain ⟨_, h, kt⟩ := w
  obtain ⟨nz, ty⟩ := kind kt h.typeLayout.objectBounds.2
  have inside := h.layout.objectBounds.2
  have noChild : Silmaril.Formats.Feather.V2.Temporal.Metadata.EmptyVector s h.field 5 4 :=
    ⟨_, h.children.1⟩
  simp [forward h.link, fieldWith, layout wf h.layout, shape h.shape, string, text h.text,
    h.nameEq, boolean h.nullable inside, number h.typeTag inside, nz, link h.typeRef,
    layout wf h.typeLayout, ty, absent h.dictionary, empty noChild, empty h.custom,
    check, require, bind, Except.bind, pure, Except.pure]

private theorem schema_at {t : Silmaril.Formats.Feather.V1.FBTable} (wf : s.wf = true)
    (inside : t.stop ≤ s.len) (w : SchemaAt ipc s t fs) :
    mixedSchema ipc s (view t) = .ok fs := by
  have fields := map_entries w.fields (fun i => do
    fieldWith s (← target s (w.first + 4 * i)) (mixedFieldKind s) MixedFlat.Field.mk)
    (fun _ _ h => leaf wf h)
  simp only [bind, Except.bind] at fields
  simp [mixedSchema, mixedSchemaWith, schemaWith, schemaFields, shape w.shape, number w.endian inside,
    elements w.vector, Nat.not_lt.mpr w.budget, empty w.custom, empty w.features, fields,
    bind, Except.bind, pure, Except.pure]

public theorem schema_eq (h : SchemaBytes ipc s fs) : MixedFlat.readSchema ipc s = .ok fs := by
  obtain ⟨msg, ⟨w⟩⟩ := h
  rw [MixedFlat.readSchema, readMixedSchema, message_at msg (by decide)]
  exact schema_at msg.header.source msg.layout.objectBounds.2 w

end Silmaril.Proofs.Formats.Feather.V2.ByteView.Mixed
