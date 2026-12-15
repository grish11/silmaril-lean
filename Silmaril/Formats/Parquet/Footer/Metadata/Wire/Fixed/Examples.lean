module

public import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Fixed.ExampleBytes
public import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Fixed.Thms
import Silmaril.Proofs.Formats.Parquet.Footer.Metadata.Wire.Fixed.Fixture

public section

namespace Silmaril.Formats.Parquet.Footer.Wire.Fixed.Examples

/-- The unchanged 253-byte PyArrow file and a synthetic second-page change
have identical footer metadata, group positions and width-3 leaf binding. -/
theorem checked (bad : Bool) :
    (∃ f : Source limits .compatible, f.bytes = source bad ∧ f.footer = ⟨68, 245⟩ ∧ f.metadata = metadata) ∧
    ∃ s, Snapshot.check (Failure := Unit) limits (source bad) = .ok s ∧
      s.footer = ⟨68, 245⟩ ∧ s.metadata = metadata ∧ s.groupCount = 2 ∧
      s.groupAt 0 = some (rg false) ∧ s.groupAt 1 = some (rg true) ∧
      ∃ b, FlatColumn.bindColumn s ⟨"f", .fixedLenByteArray, .optional⟩ = .ok b ∧
        b.columnOrdinal = 0 ∧ b.leaf = leaf ∧
        ByteStreamSplitPage.selectKind b.leaf .fixedLenByteArray = .ok (.fixedLenBytes 3) :=
  Proofs.Formats.Parquet.Footer.Wire.Fixed.Fixture.checked bad

/-- The original explicit REQUIRED root excludes the strict grammar. -/
theorem outside_strict (f : Source limits .strict) : f.bytes ≠ source false :=
  Proofs.Formats.Parquet.Footer.Wire.Fixed.Fixture.outside_strict f

/-- The original group declarations select two 32-byte intervals in footer order. -/
theorem columns (later : Bool) :
    let j := if later then 1 else 0
    let c := chunk later
    metadata.rowGroups[j]? = some (rg later) ∧ (rg later).columns[0]? = some c ∧
      Split (rg later) c.metadata ∧ c.metadata.numValues = 3 ∧
      Page.columnSpan 68 c.metadata = some ⟨offset later, offset later + 32⟩ :=
  Proofs.Formats.Parquet.Footer.Wire.Fixed.Fixture.columns later

/-- A synthetic two-leaf schema accepts exactly the ordered pair (3, 7).
Swapping widths or using a common width violates this comparison. -/
theorem heterogeneous (a b : Nat) :
    ((twoLeaves[1]?).bind (·.typeLength) = some (a : Int) ∧
      (twoLeaves[2]?).bind (·.typeLength) = some (b : Int)) ↔ a = 3 ∧ b = 7 :=
  Proofs.Formats.Parquet.Footer.Wire.Fixed.Fixture.heterogeneous a b

/-- The labeled derivative changes two bytes before the footer only. -/
theorem later_edits :
    (source true).toList = ((source false).toList.set 46 0).set 61 7 := by
  simp only [source, Bytes.toList_ofList]
  rfl

end Silmaril.Formats.Parquet.Footer.Wire.Fixed.Examples
