module

public import Silmaril.Formats.Feather.Lattice.Lossless.Ordered.Defs

/-! Correspondence between the physical Scan observation and the existing
Feather version lattice's ordered Arrow fields and rows. This relation
retains names by position. Its only text conversion is reversible UTF-8. -/

@[expose] public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.Primitive

open V1.Physical (PhysicalColumn)

/-- Untagged INT32 or ordinary UTF8. A date or time stored as INT32 is
outside the overlap, as are categorical indices and large-offset strings. -/
def Supported (cols : List PhysicalColumn) : Prop :=
  ∀ c ∈ cols, c.cells.kind = .plain ∧ V1.Plain.admitted c.type = true

/-- Both sides use the same optional payloads in the same order. V1 exposes
nullable fields even when a column contains no nulls. Text must reproduce
the original bytes. No dictionary projection or fallback value is allowed. -/
inductive Columns (n : Nat) : List PhysicalColumn → List Arrow.Field → List Arrow.Column → Prop
  | nil : Columns n [] [] []
  | int32 {cs fs vs} (name : String) (xs : List (Option Int32)) :
      xs.length = n → Columns n cs fs vs →
      Columns n (⟨name, .int32, .fixed (xs.map (Option.map V1.Fixed.Scalar.int32))⟩ :: cs)
        (⟨name, true, .int32⟩ :: fs) (xs.map (Option.map Arrow.Value.int32) :: vs)
  | utf8 {cs fs vs} (name : String) (xs : List (Option String)) :
      xs.length = n → Columns n cs fs vs →
      Columns n (⟨name, .utf8, .variable (xs.map (Option.map String.toByteArray))⟩ :: cs)
        (⟨name, true, .utf8⟩ :: fs) (xs.map (Option.map Arrow.Value.utf8) :: vs)

/-- The shared flat table forgets V2 record boundaries. The original
physical row count also determines the number of zero-width rows. -/
def Agrees (scan : Ordered.Observation) (flat : V2.FlatTable) : Prop :=
  ∃ vs, Columns scan.rowCount (Ordered.toColumns scan) flat.fields vs ∧
    flat.rows = Arrow.Body.rowsOfColumns scan.rowCount vs

end Silmaril.Formats.Feather.Lattice.Lossless.Primitive
