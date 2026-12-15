module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Defs
public import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Fixed.ExampleBytes

/-! Reuse the two original chunks and labeled corruption from the fixed footer witness. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Examples

open Silmaril.Relational

export Footer.Wire.Fixed.Examples (offset chunk rg metadata header raw source)

def schema : Schema := ⟨1, fun _ => ("f", ⟨.optional, 3⟩)⟩

def frame (later bad : Bool) : Page.Frame :=
  let start := offset later
  ⟨⟨8, 8, none, .dataV2 ⟨3, if bad then 0 else 1, 3, 9, 2, 0, false⟩⟩,
    ⟨start, start + 24⟩, ⟨start + 24, start + 32⟩⟩

def slots (later : Bool) : List (Option Bytes) :=
  [some (.ofList (if later then [127, 66, 0] else [0, 255, 1])), none,
    some (.ofList (if later then [85, 51, 17] else [128, 0, 254]))]

def batch (later : Bool) : Scan.Columns schema Cell := ⟨3, fun _ => slots later, fun _ => rfl⟩

def limits : Limits := ⟨Footer.Wire.Fixed.Examples.limits, ⟨⟨24, 1, {}⟩, 32, 8, 3⟩, 3⟩

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Examples
