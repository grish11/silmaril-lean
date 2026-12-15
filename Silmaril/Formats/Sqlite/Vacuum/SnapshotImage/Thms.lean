module

public import Silmaril.Formats.Sqlite.Vacuum.SnapshotImage.Defs
import Silmaril.Proofs.Formats.Sqlite.Vacuum.SnapshotImage.Observation

public section
namespace Silmaril.Formats.Sqlite.Vacuum.SnapshotImage

/-- Bind the actual source and result bytes to the same raw observation. -/
theorem compactInto_roundTrip {source : Bytes} {result : Result}
    (h : compactInto source = .ok result) :
    ∃ input output, decodeSupported source = .ok input ∧
      decodeSupported result.bytes = .ok output ∧ output.observation = input.observation :=
  Silmaril.Proofs.Formats.Sqlite.Vacuum.SnapshotImage.compactInto_roundTrip h

end Silmaril.Formats.Sqlite.Vacuum.SnapshotImage
