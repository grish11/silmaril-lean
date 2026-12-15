module

public import Silmaril.Formats.Sqlite.Vdbe.Snapshot.Defs
import Silmaril.Formats.Sqlite.Vacuum.SnapshotImage.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.Vdbe.Snapshot

open Silmaril.Formats Sqlite Sqlite.Vdbe.Snapshot
open Integrity.Integrated (check)

variable {interp : Integrity.Interpretation} {source : Bytes}

theorem preserved (e : Effect interp source) :
    ∃ before after, Vacuum.SnapshotImage.decodeSupported source = .ok before ∧
      Vacuum.SnapshotImage.decodeSupported e.bytes = .ok after ∧ after.observation = before.observation := by
  cases e with
  | replace plan =>
    obtain ⟨b, a, hi, ho, ht⟩ := plan.transition
    exact ⟨b, a, hi, ho, ht.1⟩
  | into _ _ hb _ _ => exact Vacuum.SnapshotImage.compactInto_roundTrip hb

end Silmaril.Proofs.Formats.Sqlite.Vdbe.Snapshot
