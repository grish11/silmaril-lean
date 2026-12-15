module

public import Silmaril.Formats.Sqlite.Vdbe.Snapshot.Defs
import Silmaril.Proofs.Formats.Sqlite.Vdbe.Snapshot.Preservation

public section
namespace Silmaril.Formats.Sqlite.Vdbe.Snapshot

open Silmaril.Formats
open Integrity.Integrated (check)

variable {interp : Integrity.Interpretation} {source : Bytes}

theorem Effect.checked (e : Effect interp source) :
    check .full interp source = .pass ∧ check .full interp e.bytes = .pass := by
  cases e with
  | replace plan => exact ⟨plan.checkedSource, plan.checkedOutput⟩
  | into _ _ _ hi ho => exact ⟨hi, ho⟩

theorem Effect.preserved (e : Effect interp source) :
    ∃ before after, Vacuum.SnapshotImage.decodeSupported source = .ok before ∧
      Vacuum.SnapshotImage.decodeSupported e.bytes = .ok after ∧ after.observation = before.observation :=
  Silmaril.Proofs.Formats.Sqlite.Vdbe.Snapshot.preserved e

end Silmaril.Formats.Sqlite.Vdbe.Snapshot
