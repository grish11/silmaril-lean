module

public import Silmaril.Formats.Feather.V2.ByteView.Defs
import Silmaril.Proofs.Formats.Feather.V2.ByteView.Schema
import Silmaril.Proofs.Formats.Feather.V2.ByteView.Metadata
import Silmaril.Formats.Arrow.BinaryView.Batch.Thms
import Silmaril.Formats.Arrow.BinaryView.Stream.Thms
import Silmaril.Formats.Arrow.BinaryView.Schema.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Prelude.Bytes.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.ByteView

open Silmaril.Formats.Arrow (Limits EnvelopeWire readBody readBody_iff readEnvelope readEnvelope_iff)
open Silmaril.Formats.Arrow.BinaryView
open Silmaril.Formats.Feather.V2.ByteView

private theorem utf8 (x : KBytes) (y : String) :
    Column.decodeUtf8 x = .ok y ↔ x.toByteArray = y.toByteArray := by
  constructor
  · unfold Column.decodeUtf8 String.fromUTF8?
    by_cases h : x.toByteArray.IsValidUTF8 <;> simp [h]
    rintro rfl
    rfl
  · intro eq
    simp [Column.decodeUtf8, String.fromUTF8?, eq, y.isValidUTF8]

private theorem texts (xs : List (Option KBytes)) (ys : List (Option String)) :
    xs.mapM (·.mapM Column.decodeUtf8) = .ok ys ↔ List.Forall₂ TextSlot xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [pure, Except.pure]
  | cons x xs ih =>
    have point (y : Option String) : x.mapM Column.decodeUtf8 = .ok y ↔ TextSlot x y := by
      cases x with
      | none => cases y <;> simp [Option.mapM, TextSlot, pure, Except.pure]
      | some b =>
        cases y <;> simp only [TextSlot, Option.map_some, Option.map_none, Option.some.injEq, ← utf8]
        all_goals cases h : Column.decodeUtf8 b <;> simp [Option.mapM, h]
    rw [List.mapM_cons]
    constructor
    · intro h
      cases first : x.mapM Column.decodeUtf8 with
      | error e => simp [first, bind, Except.bind] at h
      | ok value =>
        cases rest : xs.mapM (·.mapM Column.decodeUtf8) with
        | error e => simp [first, rest, bind, Except.bind] at h
        | ok tail =>
          simp only [first, rest, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
          subst ys
          exact .cons ((point _).mp first) ((ih _).mp rest)
    · intro h
      cases h with
      | cons head tail => rw [(point _).mpr head, (ih _).mpr tail]; rfl

variable {ipc : Limits} {limits : Column.Limits} {f : Schema.Field} {input : KBytes}
  {offset size length : Nat}
  (w : FrameAt ipc limits.dataBuffers f.nullable input offset size length)

private theorem extent : w.frame.metadata.bodyLength = length :=
  w.frame.extent.trans (KBytes.len_slice ..)

public theorem frame_exact :
    readEnvelope ipc input offset = .ok (.metadata size) ∧
    (input.slice (offset + 8) size).toList = (input.toList.drop (offset + 8)).take size ∧
    (input.slice (offset + 8 + size) length).toList =
      (input.toList.drop (offset + 8 + size)).take length ∧
    w.frame.metadata.bodyLength = length := by
  have inside := w.inside
  exact ⟨(readEnvelope_iff _ _ _ _ w.source).mpr w.envelope,
    KBytes.toList_slice _ _ _ w.source (by omega), KBytes.toList_slice _ _ _ w.source inside, extent w⟩

public theorem bind_eq :
    Batch.bindBuffers ipc limits f.nullable (input.slice (offset + 8) size)
      (input.slice (offset + 8 + size) length) = .ok w.frame := by
  have cap : ¬ ipc.bodyBytes < (input.slice (offset + 8 + size) length).len := by
    rw [KBytes.len_slice]
    exact Nat.not_lt.mpr w.bound
  have valid : (w.frame.metadata.node.nullCount > w.frame.metadata.rowCount ||
      (!f.nullable && w.frame.metadata.node.nullCount != 0)) = false := by
    rcases w.required with h | h <;> simp [Nat.not_lt.mpr w.nulls, h]
  simp only [Batch.bindBuffers, metadata_eq w.metadata, Except.mapError, bind, Except.bind,
    Batch.bindParsed, w.frame.extent, cap, w.frame.aligned, w.frame.source, w.frame.rows,
    valid, Bool.false_eq_true, w.frame.layout, ↓reduceIte, ↓reduceDIte]
  rfl

public theorem field_iff (values : Schema.Values f.kind) :
    Schema.readField ipc limits f (input.slice (offset + 8) size)
      (input.slice (offset + 8 + size) length) = .ok values ↔
    ValuesAt limits w.frame.metadata.node f.nullable w.frame.buffers f.kind values := by
  have parsed := bind_eq w
  rcases f with ⟨name, nullable, kind⟩
  change Batch.bindBuffers ipc limits nullable _ _ = _ at parsed
  cases kind
  · change List (Option KBytes) at values
    change Batch.readBinary ipc limits nullable _ _ = .ok values ↔ _
    simp [Batch.readBinary_iff, parsed, ValuesAt]
  · change List (Option String) at values
    change Batch.readUtf8 ipc limits nullable _ _ = .ok values ↔ _
    simp [Batch.readUtf8_iff, parsed, ValuesAt, texts]

public theorem record_iff (values : Schema.Values f.kind) (next : Nat) :
    Stream.readBatch ipc limits input f offset size = .ok (values, next) ↔
      ValuesAt limits w.frame.metadata.node f.nullable w.frame.buffers f.kind values ∧
      next = offset + 8 + size + length := by
  have padded : length % 8 = 0 := by simpa only [KBytes.len_slice] using w.frame.aligned
  have body := (readBody_iff ..).mpr ⟨w.aligned, padded, w.bound, w.inside, rfl⟩
  simp [Stream.readBatch_iff, Stream.BatchWire, metadata_eq w.metadata, extent w, body, field_iff w]

public theorem paired {s : KBytes} (sch : SchemaBytes ipc s f) (values : Schema.Values f.kind)
    (slots : ValuesAt limits w.frame.metadata.node f.nullable w.frame.buffers f.kind values) :
    Schema.readBatch ipc limits s (input.slice (offset + 8) size)
      (input.slice (offset + 8 + size) length) = .ok ⟨f, values⟩ :=
  (Schema.readBatch_binds ..).mpr ⟨schema_eq sch, (field_iff w values).mpr slots⟩

public theorem singleton {schemaSize : Nat} (env : EnvelopeWire ipc input.toList 0 (.metadata schemaSize))
    (sch : SchemaBytes ipc (input.slice 8 schemaSize) f) (start : 8 + schemaSize = offset)
    (values : Schema.Values f.kind)
    (slots : ValuesAt limits w.frame.metadata.node f.nullable w.frame.buffers f.kind values)
    (fuel : 1 ≤ ipc.batches) (eos : EnvelopeWire ipc input.toList (offset + 8 + size + length) .eos)
    (stop : offset + 8 + size + length + 8 = input.len) :
    Stream.read ipc limits input = .ok ⟨f, [values]⟩ := by
  have hdr := (Stream.readSchema_iff ipc input f offset).mpr
    ⟨schemaSize, (readEnvelope_iff _ _ _ _ w.source).mpr env, schema_eq sch, start.symm⟩
  have recWire := (Stream.readBatch_iff ..).mp ((record_iff w values _).mpr ⟨slots, rfl⟩)
  refine (Stream.read_iff ..).mpr ⟨w.source, offset, hdr, ?_⟩
  rw [show ipc.batches = (ipc.batches - 1) + 1 by omega]
  exact .next (frame_exact w).1 recWire (.eos ((readEnvelope_iff _ _ _ _ w.source).mpr eos) stop)

end Silmaril.Proofs.Formats.Feather.V2.ByteView
