module

public import Silmaril.Formats.Sqlite.Vacuum.SnapshotImage.Rebuild

/-! # Checked opt-in snapshot compaction

Decode the admitted source, build a compact image at the same geometry and
re-read the emitted bytes. Neither this module nor its callers authorize file
I/O or change the native CLI.
-/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Vacuum.SnapshotImage

open Silmaril.Formats

structure Result where
  bytes : Bytes
  sourceObservation : Observation
  outputObservation : Observation
  verified : outputObservation = sourceObservation

def compactInto (source : Bytes) : Except Error Result := do
  let input ← decodeSupported source
  let sourceObservation := input.observation
  let outputBytes ← encodeSupported input
  let output ← decodeSupported outputBytes
  let outputObservation := output.observation
  if h : outputObservation = sourceObservation then
    pure ⟨outputBytes, sourceObservation, outputObservation, h⟩
  else
    throw .verification

end Silmaril.Formats.Sqlite.Vacuum.SnapshotImage
