module

public import Silmaril.Formats.Sqlite.Vacuum.Rebuild

/-! # Native SQLite VACUUM slice

This module is the pure verification seam for the executable SQLite VACUUM
slice. It decodes an admitted source, plans a compact rebuild, decodes the
rebuilt bytes, and returns only after the normalized logical observation is
unchanged. IO and publication live in `tools/sqlite-vacuum-lean`.
-/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Vacuum

open Silmaril.Formats

structure Result where
  bytes : Bytes
  sourceObservation : Observation
  outputObservation : Observation
  verified : outputObservation = sourceObservation

def compactInto (source : Bytes) : Except Error Result := do
  let input ← decodeSupported source
  let outputBytes ← encodeSupported input
  let output ← decodeSupported outputBytes
  if h : output.observation = input.observation then
    pure ⟨outputBytes, input.observation, output.observation, h⟩
  else
    throw .verification

end Silmaril.Formats.Sqlite.Vacuum
