module

public import Silmaril.Formats.Feather.V2.Temporal.Metadata.MixedDay.Defs
public import Silmaril.Formats.Arrow.DateValues.Defs

/-! Mixed IPC V5 file observations retain the normalized logical schema
alongside the physical batch fold. DATE/DAY and plain INT32 share only
the buffer layout. The logical field at the same position selects the
interpretation. The existing top-level timestamp reader excludes DATE. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Temporal.MixedDay

open Arrow
open MixedFlat.Timestamp (Batch)

/-- Keep name and nullability. Reuse the ordinary and timestamp bindings
(including their UTC/absent policy). DAY is the nullable DATE32 profile. -/
inductive Storage : SchemaReader.Field → MixedFlat.Timestamp.Field → Prop where
  | mixed {f g} : FieldWire f g → Storage f g
  | day {name} : Storage ⟨name, true, .date .day⟩ ⟨name, true, .int32⟩

/-- Both metadata locations describe the same logical schema. The original
record witnesses describe storage, including signed INT32 at DAY positions. -/
structure FileAt (limits : ObservationLimits) (input : KBytes)
    (schema : SchemaReader.Schema) (storage : MixedFlat.Timestamp.Stream) where
  span : FileReader.FooterSpan input
  leading : input.read 0 6 = FileReader.magic
  padding : input.read 6 2 = 0
  trailing : input.read (input.len - 6) 6 = FileReader.magic
  lengthWord : input.read (input.len - 10) 4 = span.length
  signedLength : span.length < 2^31
  blocks : List FileBlock
  index : Metadata.MixedDay.FooterAt limits.ipc (input.slice span.start span.length) ⟨schema, blocks⟩
  schemaSize : Nat
  schemaPrefix : EnvelopeWire limits.ipc input.toList 8 (.metadata schemaSize)
  message : Metadata.MixedDay.SchemaMessage limits.ipc (input.slice 16 schemaSize) schema
  fields : List.Forall₂ Storage schema.fields storage.fields
  fits : FileReader.BlocksFit span.start (16 + schemaSize) blocks
  eos : EnvelopeWire limits.ipc input.toList (span.start - 8) .eos
  rowLimit : (storage.batches.map Batch.rowCount).sum ≤ limits.totalRows
  cellLimit : storage.fields.length * (storage.batches.map Batch.rowCount).sum ≤ limits.totalCells
  records : List.Forall₂ (fun block batch => Nonempty (Metadata.RecordAt limits.ipc input storage.fields block batch))
    blocks storage.batches

/-- Result at a DAY position. The native DATE decoder sees a single node and
its original descriptors in the full mixed body, including their offsets.
The physical observation retains nullable signed epoch days. -/
def DayRead (limits : Limits) (body : KBytes) {rows : Nat} (groups : List (MixedFlat.Group rows))
    (columns : List MixedFlat.Timestamp.Column) (i : Nat) : Prop :=
  ∃ g xs, groups[i]? = some g ∧ columns[i]? = some (.int32 xs) ∧
    xs.length = rows ∧ xs.countP Option.isNone = g.node.nullCount ∧
    DateValues.decodeBatch limits .day ⟨8, 0, 0, true⟩ ⟨rows, [g.node], g.buffers⟩ body =
      .ok (xs.map (Option.map DateInterop.Date32.toCivil))

end Silmaril.Formats.Feather.V2.Temporal.MixedDay
