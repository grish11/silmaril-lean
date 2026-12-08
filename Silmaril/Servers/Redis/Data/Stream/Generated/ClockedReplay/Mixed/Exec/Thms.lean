module

public import Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Exec.Defs
import Silmaril.Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Exec.Basic

public section

namespace Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Exec

open Silmaril.Servers.Redis (Bytes Key)
open Silmaril.Servers.Redis.Data (Limits Response Store)

/-- The number of replies from a batch execution equals the batch length. -/
theorem mixedExecBatch_length (limits : Limits) (now : UInt64) (store : Store) (batch : Batch) :
    (mixedExecBatch limits now store batch).1.length = batch.length :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Exec.mixedExecBatch_length
    limits now store batch

/-- The batch execution is sound: it produces a `BatchResult`. -/
theorem mixedExecBatch_sound (limits : Limits) (now : UInt64) (store₀ : Store)
    (batch : Batch) :
    let result := mixedExecBatch limits now store₀ batch
    BatchResult limits now store₀ batch result.1 result.2 :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Exec.mixedExecBatch_sound
    limits now store₀ batch

/-- The batch execution is a legal sequential run under `slotAtomic`.
The FIFO's `batchLog` connects the slot requests and replies to `TypedExec`'s
pairing, and `State.Legal` records the sequential threading from `store₀` to
`store₁` with every slot's step.

This bridges to `TypedExec.atomicWith`: the FIFO is a single outer-level
atomic EXEC step. -/
theorem mixedExecBatch_atomicWith (limits : Limits) (now : UInt64) (store₀ : Store)
    (batch : Batch) :
    let result := mixedExecBatch limits now store₀ batch
    TypedExec.atomicWith (slotAtomic limits now) store₀
      (.exec batch.toList) (.exec result.1) result.2 :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Exec.mixedExecBatch_atomicWith
    limits now store₀ batch

/-- `BatchResult` holds if and only if the replies and store match the
executable `mixedExecBatch`. Since `slotStep` is a total deterministic
function, the relational characterization uniquely determines the replies
and final store given the batch and shared snapshot. -/
theorem mixedExecBatch_iff (limits : Limits) (now : UInt64) (store₀ : Store) (batch : Batch)
    (replies : List Response) (store₁ : Store) :
    BatchResult limits now store₀ batch replies store₁ ↔
      mixedExecBatch limits now store₀ batch = (replies, store₁) :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Exec.mixedExecBatch_iff
    limits now store₀ batch replies store₁

/-- A clock-free batch (every slot is a list command) produces the same result
at any two timestamps. This is the typed batch analog of the standalone
clock-erasure theorems in `ClockedReplay`. -/
theorem clockFree_insensitive {limits : Limits} {now₁ now₂ : UInt64}
    {store : Store} {batch : Batch}
    (h : batchClockFree batch) :
    mixedExecBatch limits now₁ store batch = mixedExecBatch limits now₂ store batch :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Exec.clockFree_insensitive h

end Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Exec
