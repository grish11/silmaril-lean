module

public import Silmaril.Formats.Feather.Lattice.Lossless.Ordered.Thms
public import Silmaril.Formats.Feather.V1.Canonical.Examples

@[expose] public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.Ordered.Examples

open Silmaril.Relational
open V1
open Silmaril.Formats.Feather.V1.Physical.TemporalExamples (fixture fixtureFraming expected)

def temporal : Observation :=
  ofColumns 3 expected (wire_aligned Canonical.Examples.temporal_wire.physical)

/-- The independent fixture layout determines the shared table uniquely.
Both readers return the complete physical observation reconstructed from it. -/
theorem temporal_bundled :
    (FormatRelation.toLossless relation relation_lawful).rel fixture.toList temporal ∧
      temporal.rowCount = 3 ∧ toColumns temporal = expected ∧
      Physical.readFile fixtureFraming = .ok (toColumns temporal) ∧
      Canonical.readFile fixtureFraming = .ok (toColumns temporal) := by
  have wire := Canonical.Examples.temporal_wire
  obtain ⟨point, _, count, physical, canonical⟩ := of_wire wire.physical
  exact ⟨point, count, toColumns_ofColumns _, physical, canonical.mpr wire.padding⟩

theorem temporal_schema :
    List.ofFn temporal.schema.kind = [
      (("at", .int64), .temporal (.timestamp 3 "UTC")),
      (("naive", .int64), .temporal (.timestamp 0 "")),
      (("day", .int32), .temporal .date),
      (("clock", .int32), .temporal (.time 1)),
      (("note", .largeUtf8), .variable)] := rfl

-- Use the actual shared rows. The last cell is present and empty.
theorem temporal_rows :
    temporal.rows.map (fun r => (r (0 : Fin 5), r (1 : Fin 5), r (2 : Fin 5),
      r (3 : Fin 5), r (4 : Fin 5))) = [
        (some (Fixed.Scalar.int64 (-1)), some (Fixed.Scalar.int64 0),
          some (Fixed.Scalar.int32 (-719162)), some (Fixed.Scalar.int32 0), some (⟨#[0x78]⟩ : ByteArray)),
        (none, some (Fixed.Scalar.int64 86400), none, some (Fixed.Scalar.int32 86399999), none),
        (some (Fixed.Scalar.int64 1700000000123456789), none, some (Fixed.Scalar.int32 19000),
          none, some (⟨#[]⟩ : ByteArray))] := rfl

private def repeated (x : Int64) (zone : String) : Physical.PhysicalColumn :=
  ⟨"time", .int64, .temporal (.timestamp 1 zone) [some (.int64 x), none]⟩

-- Equal names, stored types, units and payloads. Swapping just the
-- timezone annotations changes the table.
example (x : Int64) :
    let a := repeated x ""
    let b := repeated x "UTC"
    ∃ (h : Aligned 2 [a, b]) (h' : Aligned 2 [b, a]),
      ofColumns 2 [a, b] h ≠ ofColumns 2 [b, a] h' := by
  have aligned (u v : String) : Aligned 2 [repeated x u, repeated x v] := by
    simp [Aligned, repeated, payload, feature, Value]
  refine ⟨aligned _ _, aligned _ _, ?_⟩
  simp [ofColumns_inj, repeated]

-- The existing mixed categorical fixture has four index rows and two levels.
example :
    ∃ obs, relation (kbytesOctets Physical.CategoryExamples.fixture) obs ∧
      toColumns obs = Physical.CategoryExamples.expected := by
  obtain ⟨_, _, wire⟩ := Physical.CategoryExamples.fixture_wire
  exact ⟨_, (of_wire wire).1, toColumns_ofColumns _⟩

-- Transposition must not identify zero rows with one zero-width row.
example (h : Aligned 0 []) (h' : Aligned 1 []) :
    ofColumns 0 [] h ≠ ofColumns 1 [] h' := by
  simp [ofColumns_inj]

end Silmaril.Formats.Feather.Lattice.Lossless.Ordered.Examples
