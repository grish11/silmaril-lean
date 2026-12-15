module

public import Silmaril.Formats.Feather.Lattice.Lossless.Primitive.Thms
public import Silmaril.Formats.Feather.V1.Plain.Examples
public import Silmaril.Formats.Feather.V2.Lz4.Examples
import Silmaril.Formats.Feather.V1.Category.Thms
import Silmaril.Formats.Feather.V2.Mixed.Thms

@[expose] public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.Primitive.Examples

open Silmaril.Relational (kbytesOctets)
open V1
open Silmaril.Formats.Feather.V1.Plain.Examples (fixture fixtureFraming)
set_option maxRecDepth 100000

def metadata : V1.Table := ⟨"", 4, [
  ⟨"n", ⟨.int32, .plain, 8, 4, 1, 24⟩, ""⟩,
  ⟨"text", ⟨.utf8, .plain, 32, 4, 1, 40⟩, ""⟩], 2, ""⟩

def numbers : List (Option Int32) := [some 1, none, some (-7), some 2147483647]
def strings : List (Option String) := [some "one", some "", none, some "é"]

def columns : List Physical.PhysicalColumn := [
  ⟨"n", .int32, .fixed (numbers.map (Option.map Fixed.Scalar.int32))⟩,
  ⟨"text", .utf8, .variable (strings.map (Option.map String.toByteArray))⟩]

/-- The existing FEA1 fixture, witnessed without either whole-file reader. -/
theorem fixture_wire :
    Physical.Wire fixtureFraming metadata (columns.map Physical.PhysicalColumn.cells) columns := by
  refine ⟨?_, by decide +kernel, ?_, rfl⟩
  · apply Category.readMetadata_sound
    have checked : (Category.readMetadata fixtureFraming).toOption =
        some (metadata, [.plain, .plain]) := by decide +kernel
    cases read : Category.readMetadata fixtureFraming <;> simp [read, Except.toOption] at checked
    rw [checked]
    rfl
  · refine .cons (.fixed ?_) (.cons (.variable ?_) (.nil _))
    · constructor <;> decide +kernel
    · constructor <;> try decide +kernel
      · constructor <;> decide +kernel
      · unfold Binary.TextWire
        decide +kernel

def scan : Ordered.Observation := Ordered.ofColumns metadata.numRows columns (Ordered.wire_aligned fixture_wire)

theorem fixture_agrees : Agrees scan V2.Lz4.Fixture.expected.flatten := by
  unfold Agrees scan
  rw [Ordered.toColumns_ofColumns, Ordered.rowCount_ofColumns]
  exact ⟨_, .int32 "n" numbers rfl (.utf8 "text" strings rfl .nil), rfl⟩

/-- Both pinned files give the same logical table with nulls in different
rows, a present empty string and a two-byte UTF-8 character. -/
theorem fixture_versions :
    let batches := V2.Lz4.Fixture.expected
    Ordered.relation (kbytesOctets fixture) scan ∧
      Lattice.v1Relation (kbytesOctets fixture) batches.flatten ∧
      Lattice.v2Relation {} (kbytesOctets V2.Lz4.Fixture.feather) batches.flatten ∧
      Category.readFile fixtureFraming = .ok (metadata, [.plain, .plain], batches.flatten) ∧
      V2.Lz4.readFile {} V2.Lz4.Fixture.feather = .ok batches := by
  have ok := ((agrees_iff_read fixture_wire _).1 fixture_agrees).1
  obtain ⟨v2point, _, v1point, read, eq⟩ := mixed_agreement fixture_wire ok
    (V2.Mixed.join_le (limits := {}) (.inr (.inl V2.Lz4.Examples.feather_rel)))
  rw [eq.mpr fixture_agrees] at v1point read
  exact ⟨(Ordered.of_wire fixture_wire).1, v1point, v2point, read, V2.Lz4.Examples.feather_read⟩

-- A positional agreement needs no name-based lookup.
example (x : Int32) (text : String) :
    let cols : List Physical.PhysicalColumn := [
      ⟨"same", .int32, .fixed [some (.int32 x), none]⟩,
      ⟨"same", .utf8, .variable [none, some text.toByteArray]⟩]
    let flat : V2.FlatTable := ⟨[⟨"same", true, .int32⟩, ⟨"same", true, .utf8⟩],
      [[some (.int32 x), none], [none, some (.utf8 text)]]⟩
    ∃ h : Ordered.Aligned 2 cols, Agrees (Ordered.ofColumns 2 cols h) flat := by
  refine ⟨by simp [Ordered.Aligned, Ordered.payload, Ordered.feature, Ordered.Value], ?_⟩
  unfold Agrees
  erw [Ordered.toColumns_ofColumns, Ordered.rowCount_ofColumns]
  exact ⟨_, .int32 "same" [some x, none] rfl (.utf8 "same" [none, some text] rfl .nil), rfl⟩

-- A tagged date is outside the overlap even when every slot is null.
example (flat : V2.FlatTable) (h : Ordered.Aligned 1 [⟨"n", .int32, .temporal .date [none]⟩]) :
    ¬ Agrees (Ordered.ofColumns _ _ h) flat := by
  intro agree
  have ok := (agrees_shape agree).1
  rw [Ordered.toColumns_ofColumns] at ok
  cases (ok _ (.head _)).1

end Silmaril.Formats.Feather.Lattice.Lossless.Primitive.Examples
