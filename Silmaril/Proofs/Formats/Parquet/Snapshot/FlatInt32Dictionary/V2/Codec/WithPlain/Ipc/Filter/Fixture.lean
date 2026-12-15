module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Filter.Thms
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.ExampleBytes
import all Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Fixture

namespace Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Filter

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Relational
open Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Filter
open Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Projection (Selection request wire)
open Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Examples (limits source rows)
open Snapshot.FlatInt32Dictionary.ToIpc (schema)
open Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc (columns)
open WholeFile.Ordered.V2Plain.Binary.Writer (Bounds)
open Arrow.RecursiveSchema.Binary.Stream.Writer (Readback)

public theorem omitted :
    let select : Selection := fun _ => Scan.Projection.ofArray #[]
    let keep : Predicate := fun s r =>
      if h : 0 < s.width then (r ⟨0, h⟩).map (fun x => decide (5 < x)) else none
    let ipc : Arrow.RecursiveSchema.Binary.Stream.Limits :=
      { schema := { depth := 0, ipc := { batches := 1, fields := 0, rows := 2, metadataBytes := 104, bodyBytes := 0 } },
        slots := 0 }
    let bytes := wire (select _) (retained keep [rows])
    convert limits ⟨73, 92⟩ ipc source select keep = .ok bytes ∧
      Readback ipc ⟨[]⟩ [⟨2, [[], []]⟩] bytes := by
  intro select keep ipc bytes
  let q := select (schema Fixture.file.fields)
  have caps : Bounds ipc (request q) ((retained keep Fixture.file.parts).map (columns Fixture.file.fields)) := by
    apply (bounds_iff q _).mpr
    refine ⟨by decide, by decide, by decide, by decide +kernel, by decide +kernel, ?_⟩
    intro n mem
    change n ∈ [2] at mem
    cases List.mem_singleton.mp mem
    decide +kernel
  obtain ⟨success, back, _⟩ := convert_complete Fixture.file Fixture.fits select keep caps
  exact ⟨success, back⟩

public theorem unknown :
    let keep : Predicate := fun _ _ => none
    let ipc : Arrow.RecursiveSchema.Binary.Stream.Limits :=
      { schema := { depth := 1, ipc := { batches := 1, fields := 1, rows := 0, metadataBytes := 152, bodyBytes := 0 } },
        slots := 0 }
    let bytes := wire (.id _) (retained keep [rows])
    convert limits ⟨73, 92⟩ ipc source Scan.Projection.id keep = .ok bytes ∧
      Readback ipc ⟨[.node "x" true (.wire .int32) []]⟩ [⟨0, []⟩] bytes := by
  intro keep ipc bytes
  let q := Scan.Projection.id (schema Fixture.file.fields)
  have caps : Bounds ipc (request q) ((retained keep Fixture.file.parts).map (columns Fixture.file.fields)) := by
    apply (bounds_iff q _).mpr
    refine ⟨by decide, by decide, by decide, by decide +kernel, by decide +kernel, ?_⟩
    intro n mem
    change n ∈ [0] at mem
    cases List.mem_singleton.mp mem
    decide +kernel
  obtain ⟨success, back, _⟩ := convert_complete Fixture.file Fixture.fits Scan.Projection.id keep caps
  exact ⟨success, back⟩

end Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Filter
