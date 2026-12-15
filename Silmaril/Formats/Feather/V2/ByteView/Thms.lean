module

public import Silmaril.Formats.Feather.V2.ByteView.Defs
import Silmaril.Proofs.Formats.Feather.V2.ByteView.Schema
import Silmaril.Proofs.Formats.Feather.V2.ByteView.Metadata
import Silmaril.Proofs.Formats.Feather.V2.ByteView.Read

/-! Byte witnesses for the existing Arrow singleton view reader.
Schema and metadata results are forward laws. The payload converses
assume the original frame, including shape, counts and region geometry. -/

public section

namespace Silmaril.Formats.Feather.V2.ByteView

open Arrow (Limits EnvelopeWire readEnvelope)
open Arrow.BinaryView

variable {ipc : Limits} {s : KBytes} {f : Schema.Field}

/-- Retain the original name, nullable flag and exact view kind. -/
theorem schema_eq (h : SchemaBytes ipc s f) :
    Schema.readMessage ipc s = .ok f :=
  Proofs.Formats.Feather.V2.ByteView.schema_eq h

variable {cap rows total first length : Nat} {m : BatchMetadata s cap}

/-- Recover the ordered descriptors, original count address, node and lengths. -/
theorem metadata_eq (w : MetadataAt ipc m) :
    readBatchMetadata ipc cap s = .ok m :=
  Proofs.Formats.Feather.V2.ByteView.metadata_eq w

/-- A bad sign, count cap or descriptor total fails before individual descriptors. -/
theorem count_error (w : VectorsAt ipc s length rows total first) {n : Nat}
    (word : s.readLE first 8 = some n) (bad : ¬ (n < 2^63 ∧ n ≤ cap ∧ total = 2 + n)) :
    readBatchMetadata ipc cap s =
      .error (if 2^63 ≤ n then .negativeCount else if cap < n then .dataBufferLimit
        else .descriptorCount (2 + n) total) :=
  Proofs.Formats.Feather.V2.ByteView.count_error w word bad

variable {limits : Column.Limits} {input : KBytes} {offset size : Nat}
  (w : FrameAt ipc limits.dataBuffers f.nullable input offset size length)

/-- Identify the original metadata and padded body following the checked envelope. -/
theorem frame_exact :
    readEnvelope ipc input offset = .ok (.metadata size) ∧
    (input.slice (offset + 8) size).toList = (input.toList.drop (offset + 8)).take size ∧
    (input.slice (offset + 8 + size) length).toList =
      (input.toList.drop (offset + 8 + size)).take length ∧
    w.frame.metadata.bodyLength = length :=
  Proofs.Formats.Feather.V2.ByteView.frame_exact w

/-- Recover the exact frame. The existing Batch.frame_buffer_exact and
Batch.frame_data_at give the bounded original regions in order. -/
theorem bind_eq :
    Batch.bindBuffers ipc limits f.nullable (input.slice (offset + 8) size)
      (input.slice (offset + 8 + size) length) = .ok w.frame :=
  Proofs.Formats.Feather.V2.ByteView.bind_eq w

/-- Column limits bound rows, data buffers, total input bytes, each present
value and the sum of present lengths, counting shared bytes repeatedly.
The last check follows slot selection and precedes string decoding. -/
theorem field_iff (values : Schema.Values f.kind) :
    Schema.readField ipc limits f (input.slice (offset + 8) size)
      (input.slice (offset + 8 + size) length) = .ok values ↔
    ValuesAt limits w.frame.metadata.node f.nullable w.frame.buffers f.kind values :=
  Proofs.Formats.Feather.V2.ByteView.field_iff w values

/-- A framed read recovers exactly the admitted nullable slots and next
cursor. Only Utf8View requires the original bytes to encode the string. -/
theorem record_iff (values : Schema.Values f.kind) (next : Nat) :
    Stream.readBatch ipc limits input f offset size = .ok (values, next) ↔
      ValuesAt limits w.frame.metadata.node f.nullable w.frame.buffers f.kind values ∧
      next = offset + 8 + size + length :=
  Proofs.Formats.Feather.V2.ByteView.record_iff w values next

/-- Bind independently witnessed schema metadata and record slices. -/
theorem paired (sch : SchemaBytes ipc s f) (values : Schema.Values f.kind)
    (slots : ValuesAt limits w.frame.metadata.node f.nullable w.frame.buffers f.kind values) :
    Schema.readBatch ipc limits s (input.slice (offset + 8) size)
      (input.slice (offset + 8 + size) length) = .ok ⟨f, values⟩ :=
  Proofs.Formats.Feather.V2.ByteView.paired w sch values slots

/-- The contiguous schema, record and terminal EOS suffice for the
existing singleton stream reader. No parser or decoder success is assumed. -/
theorem singleton {schemaSize : Nat} (env : EnvelopeWire ipc input.toList 0 (.metadata schemaSize))
    (sch : SchemaBytes ipc (input.slice 8 schemaSize) f) (start : 8 + schemaSize = offset)
    (values : Schema.Values f.kind)
    (slots : ValuesAt limits w.frame.metadata.node f.nullable w.frame.buffers f.kind values)
    (fuel : 1 ≤ ipc.batches) (eos : EnvelopeWire ipc input.toList (offset + 8 + size + length) .eos)
    (stop : offset + 8 + size + length + 8 = input.len) :
    Stream.read ipc limits input = .ok ⟨f, [values]⟩ :=
  Proofs.Formats.Feather.V2.ByteView.singleton w env sch start values slots fuel eos stop

end Silmaril.Formats.Feather.V2.ByteView
