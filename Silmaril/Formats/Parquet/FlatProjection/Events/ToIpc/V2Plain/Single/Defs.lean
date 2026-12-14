module

public import Silmaril.Formats.Parquet.FlatProjection.Events.Defs

public section

namespace Silmaril.Formats.Parquet.FlatProjection.Events

open Silmaril.Relational

/-- The complete projection of one named flat INT32 leaf. -/
@[expose] def singleInt32Schema (name : String) (nullable : Bool) : Scan.Schema String Kind :=
  ⟨1, fun _ => (name, .int32 nullable)⟩

/-- One aligned batch followed by EOS. Each supplied slot becomes a whole
row, including nulls. No reader output is used to construct the trace. -/
@[expose] def singleInt32Trace (name : String) (nullable : Bool) (slots : List (Option Int32)) :
    Arrow.Events.Trace (singleInt32Schema name nullable) Cell Error :=
  ⟨[AlignedColumns.ofRows (slots.map (fun slot _ => slot))], .eos⟩

end Silmaril.Formats.Parquet.FlatProjection.Events
