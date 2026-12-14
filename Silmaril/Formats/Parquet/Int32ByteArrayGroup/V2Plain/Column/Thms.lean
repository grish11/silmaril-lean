module

public import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Thms
public import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Column.Defs
import Silmaril.Proofs.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Column

/-! Agreement and admission for one selected codec-0 INT32 column. -/

public section

namespace Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain

variable {limits : Limits} {layout : FlatColumn.Layout} {span : Footer.Span}

/-- The reader and the independent witness have identical ordered frames
and identical lists of slots per page, before concatenation. -/
theorem callbackPages_eq {leaf : Footer.SchemaElement} {metadata : Footer.ColumnMetadata} {source : Bytes}
    {actual frames : List Page.Frame} {decoded pages : List (List (Option Int32))}
    (codec : metadata.codec = 0)
    (wire : Page.HeaderWire.ChunkFrames limits.column.framing source span frames)
    (witness : List.Forall₂ (FrameSlots layout metadata.codec source) frames pages)
    (parsed : Page.readChunk limits.column.framing source span = .ok actual)
    (calls : List.Forall₂ (FlatColumn.CallbackWire (decodeInt32 limits layout) leaf metadata source) actual decoded) :
    actual = frames ∧ decoded = pages :=
  Proofs.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Column.callbackPages_eq codec wire witness parsed calls

/-- At the given footer ordinals, a successful read returns all slots of
the independent required or optional V2 PLAIN INT32 chunk, in order.
The binding fixes the repetition and the witness uses the reader's framing limits. -/
theorem readColumn_eq {snapshot : Snapshot.Checked} {name : String}
    {binding : FlatColumn.Binding snapshot ⟨name, .int32, layout⟩} {index : Nat}
    {group : Footer.RowGroup} {column : Footer.ColumnChunk} {observed expected : List (Option Int32)}
    (atGroup : snapshot.groupAt index = some group) (atColumn : group.columns[binding.columnOrdinal]? = some column)
    (witness : FlatColumn.Expanded.OrderedInt32.Column limits.column.framing group column span
      .uncompressed expected layout binding)
    (read : FlatColumn.readColumn binding limits.column Plain.ByteArray.File.policy
      (decodeInt32 limits layout) index = .ok observed) : observed = expected :=
  Proofs.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Column.readColumn_eq atGroup atColumn witness read

/-- The bound required or optional column passes both walks over the serialized
frames and returns the witnessed slots in order, including every null. -/
theorem readColumnFor_complete {snapshot : Snapshot.Checked} {name : String}
    {binding : FlatColumn.Binding snapshot ⟨name, .int32, layout⟩} {index : Nat}
    {group : Footer.RowGroup} {column : Footer.ColumnChunk} {expected : List (Option Int32)}
    (atGroup : snapshot.groupAt index = some group) (atColumn : group.columns[binding.columnOrdinal]? = some column)
    (witness : FlatColumn.Expanded.OrderedInt32.Column limits.column.framing group column span
      .uncompressed expected layout binding)
    (fits : ColumnFits limits.column snapshot.bytes group column span) :
    FlatColumn.readColumnFor .uncompressed binding limits.column Plain.ByteArray.File.policy
      (decodeInt32 limits layout) index = .ok expected :=
  Proofs.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Column.readColumnFor_complete atGroup atColumn witness fits

end Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain
