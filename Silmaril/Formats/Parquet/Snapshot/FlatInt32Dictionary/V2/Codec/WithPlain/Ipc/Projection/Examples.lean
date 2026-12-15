module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Projection.Thms
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.ExampleBytes
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Projection.Fixture

public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Projection.Examples

open Silmaril.Relational
open WithPlain.Examples (limits source rows)
open Arrow.RecursiveSchema.Binary.Stream.Writer (Readback)

/-- With no fields, the original strict file still emits twelve rows
in one batch at zero depth, width, slots and body budget. -/
theorem empty_projection :
    let select : Selection := fun _ => Scan.Projection.ofArray #[]
    let ipc : Arrow.RecursiveSchema.Binary.Stream.Limits :=
      { schema := { depth := 0, ipc := { batches := 1, fields := 0, rows := 12, metadataBytes := 104, bodyBytes := 0 } },
        slots := 0 }
    let bytes := wire (select _) [rows]
    convert limits ⟨73, 92⟩ ipc source select = .ok bytes ∧
      Readback ipc ⟨[]⟩ [⟨12, List.replicate 12 []⟩] bytes :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Projection.empty_projection

/-- Request the same nullable leaf twice, preserving every slot in both positions. -/
theorem repeated_projection :
    let select : Selection := fun s =>
      if h : 0 < s.width then Scan.Projection.ofArray #[⟨0, h⟩, ⟨0, h⟩] else Scan.Projection.id s
    let ipc : Arrow.RecursiveSchema.Binary.Stream.Limits :=
      { schema := { depth := 1, ipc := { batches := 1, fields := 2, rows := 12, metadataBytes := 240, bodyBytes := 112 } },
        slots := 24 }
    let bytes := wire (select _) [rows]
    let xs := FlatScan.Snappy.V2.Examples.slots
    convert limits ⟨73, 92⟩ ipc source select = .ok bytes ∧
      Readback ipc ⟨List.replicate 2 (.node "x" true (.wire .int32) [])⟩
        [⟨12, xs.map (fun x => [x.map .int32, x.map .int32])⟩] bytes :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Projection.repeated_projection

end Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Projection.Examples
