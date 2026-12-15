module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Thms
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.ExampleBytes
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Fixture

public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Examples

open WithPlain.Examples (limits fields source rows)
open Arrow.RecursiveSchema.Binary.Stream (read)

/-- The strict 146-byte file emits one 384-byte stream at the exact
record limits. A zero-batch limit refuses the same source. -/
theorem strict :
    let ipc : Arrow.RecursiveSchema.Binary.Stream.Limits :=
      { schema := { depth := 1, ipc := { batches := 1, fields := 1, rows := 12, metadataBytes := 152, bodyBytes := 56 } },
        slots := 12 }
    let bytes := wire fields [rows]
    convert limits ⟨73, 92⟩ ipc source = .ok bytes ∧ bytes.len = 384 ∧
    (∃ trace, read ipc bytes = .ok trace ∧ trace.schema = schema fields ∧
      trace.batches.map (·.observed) = [batch fields rows] ∧ trace.terminal = .eos 1 376) ∧
    convert limits ⟨73, 92⟩ { ipc with schema.ipc.batches := 0 } source = .error (.writer (.batchLimit 1 0)) :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.strict

end Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Examples
