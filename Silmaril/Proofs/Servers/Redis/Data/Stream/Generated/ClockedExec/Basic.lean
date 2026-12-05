module

public import Silmaril.Servers.Redis.Data.Stream.Generated.ClockedExec.Defs
import Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Thms

set_option linter.unusedSimpArgs false

public section

namespace Silmaril.Proofs.Servers.Redis.Data.Stream.Generated.ClockedExec

open Silmaril.Servers.Redis (Key Bytes)
open Silmaril.Servers.Redis.Data
open Silmaril.Servers.Redis.Data.Stream
open Silmaril.Servers.Redis.Data.Stream.Generated
open Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay
open Silmaril.Servers.Redis.Data.Stream.Generated.ClockedExec

/-! ## Core iff: executable batch = relational specification -/

/-- The executable batch replay satisfies its relational specification. -/
theorem execBatch_sound (now : UInt64) (store₀ : Store) (batch : Batch) :
    BatchResult now store₀ batch (execBatchFull now store₀ batch).1
      (execBatchFull now store₀ batch).2 :=
  ClockedReplay.replayTrace_sound store₀ (sharedTrace now batch)

/-- The relational batch result holds for given responses and final store if and
only if they equal those of the executable `execBatch`. -/
theorem execBatch_iff (now : UInt64) (store₀ : Store) (batch : Batch)
    (replies : List Response) (store₁ : Store) :
    ExecResult now store₀ batch replies store₁ ↔
    execResponses now store₀ batch = replies ∧
      (execBatch now store₀ batch).2 = store₁ := by
  change (∃ ops, TraceResult store₀ (sharedTrace now batch) ops store₁ ∧
    ops.map Silmaril.Servers.State.Op.resp = replies) ↔ _
  rw [ClockedReplay.replayTrace_iff]
  constructor
  · rintro ⟨hresp, hstore⟩
    exact ⟨hresp, hstore⟩
  · rintro ⟨hresp, hstore⟩
    exact ⟨hresp, hstore⟩

/-- The response list has the same length as the batch. -/
theorem execResponses_length (now : UInt64) (store : Store) (batch : Batch) :
    (execResponses now store batch).length = batch.length := by
  unfold execResponses execBatch
  simp only [List.length_map]
  have sound := ClockedReplay.replayTrace_sound store (sharedTrace now batch)
  have hreq := sound.2
  have hlen : (replayTrace store (sharedTrace now batch)).1.length =
      (sharedTrace now batch).length := by
    rw [← List.length_map (f := Silmaril.Servers.State.Op.req), hreq]
  rw [hlen, sharedTrace_length]

/-! ## Erased shared traces are equal -/

private theorem erased_sharedTrace_eq (now₁ now₂ : UInt64) (batch : Batch) :
    (sharedTrace now₁ batch).map eraseTime = (sharedTrace now₂ batch).map eraseTime := by
  simp [sharedTrace, eraseTime, List.map_map, Function.comp_def]

/-! ## Clock erasure for insensitive batches -/

/-- If every command in a batch is clock-insensitive, then any two shared
snapshots produce the same responses and the same final store. -/
theorem clockInsensitive_batch {now₁ now₂ : UInt64} {store : Store} {batch : Batch}
    (h : batchClockInsensitive batch) :
    execBatch now₁ store batch = execBatch now₂ store batch := by
  unfold execBatch
  have h₁ : ∀ tc ∈ sharedTrace now₁ batch, isClockInsensitive tc.2 = true := by
    intro tc hmem; simp [sharedTrace] at hmem
    obtain ⟨cmd, hcmd, rfl⟩ := hmem; exact h cmd hcmd
  have h₂ : ∀ tc ∈ sharedTrace now₂ batch, isClockInsensitive tc.2 = true := by
    intro tc hmem; simp [sharedTrace] at hmem
    obtain ⟨cmd, hcmd, rfl⟩ := hmem; exact h cmd hcmd
  have e₁ := ClockedReplay.clockInsensitive_trace store (sharedTrace now₁ batch) h₁
  have e₂ := ClockedReplay.clockInsensitive_trace store (sharedTrace now₂ batch) h₂
  have hse := erased_sharedTrace_eq now₁ now₂ batch
  have hresp : replayResponses store (sharedTrace now₁ batch) =
      replayResponses store (sharedTrace now₂ batch) :=
    e₁.1.trans (hse ▸ e₂.1.symm)
  have hstore : (replayTrace store (sharedTrace now₁ batch)).2 =
      (replayTrace store (sharedTrace now₂ batch)).2 :=
    e₁.2.trans (hse ▸ e₂.2.symm)
  show (let trace := sharedTrace now₁ batch
        let r := ClockedReplay.replayTrace store trace
        (r.1.map Silmaril.Servers.State.Op.resp, r.2)) =
       (let trace := sharedTrace now₂ batch
        let r := ClockedReplay.replayTrace store trace
        (r.1.map Silmaril.Servers.State.Op.resp, r.2))
  exact Prod.ext hresp hstore

end Silmaril.Proofs.Servers.Redis.Data.Stream.Generated.ClockedExec
