module

public import Silmaril.Servers.Redis.Data.Stream.Generated.ClockedExec.Defs
import Silmaril.Proofs.Servers.Redis.Data.Stream.Generated.ClockedExec.Basic

public section

namespace Silmaril.Servers.Redis.Data.Stream.Generated.ClockedExec

/-- The executable batch replay satisfies its relational specification:
the operations form a legal sequential run of `timedStep` from the initial
store with the shared snapshot, and their requests match the shared trace. -/
theorem execBatch_sound (now : UInt64) (store₀ : Store) (batch : Batch) :
    BatchResult now store₀ batch (execBatchFull now store₀ batch).1
      (execBatchFull now store₀ batch).2 :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedExec.execBatch_sound now store₀ batch

/-- The relational batch result holds for given responses and final store if
and only if they equal those of the executable `execBatch`. Since `timedStep`
is a total function, the relational characterization uniquely determines the
responses and final store given the batch and shared snapshot. -/
theorem execBatch_iff (now : UInt64) (store₀ : Store) (batch : Batch)
    (replies : List Response) (store₁ : Store) :
    ExecResult now store₀ batch replies store₁ ↔
    execResponses now store₀ batch = replies ∧
      (execBatch now store₀ batch).2 = store₁ :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedExec.execBatch_iff now store₀ batch replies store₁

/-- The response list has the same length as the batch. -/
theorem execResponses_length (now : UInt64) (store : Store) (batch : Batch) :
    (execResponses now store batch).length = batch.length :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedExec.execResponses_length now store batch

/-- If every command in a batch is clock-insensitive, then any two shared
snapshots produce the same responses and the same final store. -/
theorem clockInsensitive_batch {now₁ now₂ : UInt64} {store : Store} {batch : Batch}
    (h : batchClockInsensitive batch) :
    execBatch now₁ store batch = execBatch now₂ store batch :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedExec.clockInsensitive_batch h

end Silmaril.Servers.Redis.Data.Stream.Generated.ClockedExec
