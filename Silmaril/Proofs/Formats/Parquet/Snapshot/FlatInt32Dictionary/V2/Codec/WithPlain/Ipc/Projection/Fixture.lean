module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Projection.Thms
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.ExampleBytes
import all Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Fixture

namespace Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Projection

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Relational
open Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Projection
open Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Examples (limits source rows)
open Snapshot.FlatInt32Dictionary.ToIpc (schema)
open Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc (columns)
open WholeFile.Ordered.V2Plain.Binary.Writer (Bounds RecordBounds)
open Arrow.RecursiveSchema.Binary.Stream.Writer (Readback)

public theorem empty_projection :
    let select : Selection := fun _ => Scan.Projection.ofArray #[]
    let ipc : Arrow.RecursiveSchema.Binary.Stream.Limits :=
      { schema := { depth := 0, ipc := { batches := 1, fields := 0, rows := 12, metadataBytes := 104, bodyBytes := 0 } },
        slots := 0 }
    let bytes := wire (select _) [rows]
    convert limits ⟨73, 92⟩ ipc source select = .ok bytes ∧
      Readback ipc ⟨[]⟩ [⟨12, List.replicate 12 []⟩] bytes := by
  intro select ipc bytes
  let q := select (schema Fixture.file.fields)
  have caps : Bounds ipc (request q) (Fixture.file.parts.map (columns Fixture.file.fields)) := by
    refine ⟨by decide, by decide, by decide, by decide +kernel, by decide +kernel, ?_⟩
    intro g mem
    cases List.mem_singleton.mp mem
    change RecordBounds ipc 12 []
    exact ⟨by decide, by decide, by decide, by decide, by decide, by simp, by decide, by decide, by decide, by decide⟩
  obtain ⟨success, back, _⟩ := convert_complete Fixture.file Fixture.fits select caps
  exact ⟨success, back⟩

public theorem repeated_projection :
    let select : Selection := fun s =>
      if h : 0 < s.width then Scan.Projection.ofArray #[⟨0, h⟩, ⟨0, h⟩] else Scan.Projection.id s
    let ipc : Arrow.RecursiveSchema.Binary.Stream.Limits :=
      { schema := { depth := 1, ipc := { batches := 1, fields := 2, rows := 12, metadataBytes := 240, bodyBytes := 112 } },
        slots := 24 }
    let bytes := wire (select _) [rows]
    let xs := FlatScan.Snappy.V2.Examples.slots
    convert limits ⟨73, 92⟩ ipc source select = .ok bytes ∧
      Readback ipc ⟨List.replicate 2 (.node "x" true (.wire .int32) [])⟩
        [⟨12, xs.map (fun x => [x.map .int32, x.map .int32])⟩] bytes := by
  intro select ipc bytes xs
  let q := select (schema Fixture.file.fields)
  have caps : Bounds ipc (request q) (Fixture.file.parts.map (columns Fixture.file.fields)) := by
    refine ⟨by decide, by decide, by decide, by decide +kernel, by decide +kernel, ?_⟩
    intro g mem
    cases List.mem_singleton.mp mem
    refine ⟨by decide, by decide, by decide, by decide, by decide, ?_,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    intro c mem
    obtain ⟨_, rfl⟩ := List.mem_ofFn.mp mem
    change 0 < 2^31
    decide
  obtain ⟨success, back, _⟩ := convert_complete Fixture.file Fixture.fits select caps
  exact ⟨success, back⟩

end Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Projection
