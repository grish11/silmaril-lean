module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Filter.Thms
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.ExampleBytes
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Filter.Fixture

public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Filter.Examples

open Silmaril.Relational
open Projection (Selection)
open WithPlain.Examples (limits source rows)
open Arrow.RecursiveSchema.Binary.Stream.Writer (Readback)

/-- The nullable x is used only by the predicate. Two rows survive
from the twelve original slots, even with zero projected fields. -/
theorem omitted :
    let select : Selection := fun _ => Scan.Projection.ofArray #[]
    let keep : Predicate := fun s r =>
      if h : 0 < s.width then (r ⟨0, h⟩).map (fun x => decide (5 < x)) else none
    let ipc : Arrow.RecursiveSchema.Binary.Stream.Limits :=
      { schema := { depth := 0, ipc := { batches := 1, fields := 0, rows := 2, metadataBytes := 104, bodyBytes := 0 } },
        slots := 0 }
    let bytes := Projection.wire (select _) (retained keep [rows])
    convert limits ⟨73, 92⟩ ipc source select keep = .ok bytes ∧
      Readback ipc ⟨[]⟩ [⟨2, [[], []]⟩] bytes :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Filter.omitted

/-- An unknown predicate keeps no rows. The nullable declaration
and one empty record survive at zero row, body and slot limits. -/
theorem unknown :
    let keep : Predicate := fun _ _ => none
    let ipc : Arrow.RecursiveSchema.Binary.Stream.Limits :=
      { schema := { depth := 1, ipc := { batches := 1, fields := 1, rows := 0, metadataBytes := 152, bodyBytes := 0 } },
        slots := 0 }
    let bytes := Projection.wire (.id _) (retained keep [rows])
    convert limits ⟨73, 92⟩ ipc source Scan.Projection.id keep = .ok bytes ∧
      Readback ipc ⟨[.node "x" true (.wire .int32) []]⟩ [⟨0, []⟩] bytes :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Filter.unknown

end Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Filter.Examples
