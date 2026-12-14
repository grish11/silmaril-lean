module

public import Silmaril.Formats.Arrow.MetadataWriter.Defs
import Silmaril.Proofs.Formats.Arrow.MetadataWriter.Record

public section

namespace Silmaril.Formats.Arrow.MetadataWriter

/-- Raw V5 RecordBatch metadata serialization suffices for the checked writer's
full-window read. The same limits recover every node and buffer in order,
the row count and the body length. Body layout is a separate check. -/
theorem readMessage_record_of_serialize {limits : Limits} {record : RecordBatch} {length : Nat} {bytes : KBytes}
    (serialized : serialize limits ⟨.recordBatch record, length⟩ = .ok bytes) :
    readMessage limits (bytes.slice 0 bytes.len) = .ok ⟨.recordBatch record, length⟩ :=
  Proofs.Formats.Arrow.MetadataWriter.Record.readMessage_record_of_serialize serialized

end Silmaril.Formats.Arrow.MetadataWriter
