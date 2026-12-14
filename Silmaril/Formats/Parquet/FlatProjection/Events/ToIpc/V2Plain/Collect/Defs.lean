module

public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.Defs

public section

namespace Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc

open Silmaril.Relational

/-- Project one position of an Arrow row observation, retaining its column
kind and all nullable cells. Only an out-of-bounds position returns `none`. -/
@[expose] def collectedColumn? (table : Scan.Observation String Cell) (position : Nat) :
    Option Arrow.MixedFlat.Timestamp.Column :=
  if h : position < table.schema.width then
    let i : Fin table.schema.width := ⟨position, h⟩
    some (column (table.schema.kind i).2 (table.rows.map (· i)))
  else none

end Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc
