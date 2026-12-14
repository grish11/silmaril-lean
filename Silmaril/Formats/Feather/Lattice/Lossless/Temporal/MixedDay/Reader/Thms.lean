module

public import Silmaril.Formats.Feather.Lattice.Lossless.Temporal.MixedDay.Thms
public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Reader.Thms

/-! The opt-in mixed DAY file reader retains batch cuts. Only the ordered
Scan concatenates corresponding columns across batches. -/

public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.Temporal.MixedDay

open V2.Temporal.MixedDay

variable {limits : Arrow.ObservationLimits} {input : KBytes} {result : Reader.Result}

/-- Native success suffices. A shared V1/V2 Scan additionally requires
every field to be nullable, including ordinary and timestamp fields. -/
theorem read_representable (h : Reader.read limits input = .ok result) :
    (∃! obs, Represents result.schema result.storage obs) ↔ ∀ f ∈ result.schema.fields, f.nullable = true := by
  obtain ⟨w⟩ := Reader.sound h
  exact representable w

/-- Exact agreement with an independently witnessed V1 file, including
the logical date tag, timestamp annotations and all positional slots. -/
theorem read_agreement {a : KBytes} {framing : V1.LegacyFraming a} {table : V1.Table}
    {cells : List V1.Physical.Cells} {cs : List V1.Physical.PhysicalColumn}
    (v1 : V1.Physical.Wire framing table cells cs)
    (h : Reader.read limits input = .ok result)
    (nullable : ∀ f ∈ result.schema.fields, f.nullable = true) :
    let x := Ordered.ofColumns table.numRows cs (Ordered.wire_aligned v1)
    Ordered.relation (Relational.kbytesOctets a) x ∧
      V1.Physical.readFile framing = .ok (Ordered.toColumns x) ∧
      ∃! y, Represents result.schema result.storage y ∧
        (x = y ↔ table.numRows = rowCount result.storage ∧ Columns result.schema result.storage cs) := by
  obtain ⟨w⟩ := Reader.sound h
  obtain ⟨rel, legacy, _, both⟩ := agreement v1 w nullable
  exact ⟨rel, legacy, both⟩

end Silmaril.Formats.Feather.Lattice.Lossless.Temporal.MixedDay
