module

public import Silmaril.Formats.Feather.V2.Temporal.Reader.Defs

/-! Opt-in uncompressed IPC V5 file reader with nullable DATE32 at any
position. The existing temporal and flat readers are unchanged. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Temporal.MixedDay.Reader

open Arrow

/-- The logical field at each position distinguishes signed epoch days
from ordinary signed INT32 values in the original batches. -/
structure Result where
  schema : SchemaReader.Schema
  storage : MixedFlat.Timestamp.Stream
  deriving DecidableEq

/-- Only nullable DATE/DAY adds a storage binding. MILLISECOND (including
the omitted unit) and nonnullable dates have no binding in this profile. -/
def bindField (field : SchemaReader.Field) (position : Nat) :
    Except MixedFlat.Timestamp.Error MixedFlat.Timestamp.Field :=
  match field.type with
  | .date .day =>
    if field.nullable then .ok ⟨field.name, true, .int32⟩
    else .error (.fieldType position field.type)
  | _ => MixedFlat.Timestamp.bindField field position

/-- Compare the logical schemas before assigning storage. The original
footer index must cover every record up to the pre-footer marker.
The shared block reader checks extents and cumulative row and cell limits. -/
def read (limits : ObservationLimits) (input : KBytes) : Except Temporal.Reader.Error Result := do
  let ipc := limits.ipc
  let span ← (FileReader.readFooterSpan ipc input).mapError .ipc
  let footer ← (SchemaReader.readFileFooter ipc (input.slice span.start span.length)).mapError .ipc
  let env ← (readEnvelope ipc input 8).mapError .ipc
  let .metadata size := env | throw (.ipc (.malformed .schemaOrder))
  if footer.blocks.length > ipc.batches then throw (.ipc (.limit .batches))
  if ¬ FileReader.BlocksFit span.start (16 + size) footer.blocks then throw (.ipc (.malformed .batchLayout))
  let marker ← (readEnvelope ipc input (span.start - 8)).mapError .ipc
  let .eos := marker | throw (.ipc (.malformed .trailingBytes))
  let schema ← (SchemaReader.readMessage ipc (input.slice 16 size)).mapError .ipc
  if schema ≠ footer.schema then throw .schemaMismatch
  if schema.endianness ≠ .little then throw (.binding .bigEndian)
  if schema.fields.length > ipc.fields then throw (.ipc (.limit .fields))
  let fields ← (schema.fields.zipIdx.mapM fun (f, i) => bindField f i).mapError .binding
  let batches ← Temporal.Reader.readBlocks limits input fields 0 0 footer.blocks
  return ⟨schema, ⟨fields, batches⟩⟩

end Silmaril.Formats.Feather.V2.Temporal.MixedDay.Reader
