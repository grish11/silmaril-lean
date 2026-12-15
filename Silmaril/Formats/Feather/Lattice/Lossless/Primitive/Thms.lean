module

public import Silmaril.Formats.Feather.Lattice.Lossless.Primitive.Defs
public import Silmaril.Formats.Feather.Lattice.Lossless.Ordered.Thms
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Primitive

public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.Primitive

open Silmaril.Relational (kbytesOctets)
open V1
open V1.Physical (Cells PhysicalColumn)

/-- Independent physical membership and the plain type restriction suffice
for the existing V1 logical wire and reader. No successful conversion or
reader execution is assumed. Explicit and elided NONE tags are both allowed. -/
theorem of_wire {input : KBytes} {framing : LegacyFraming input} {table : V1.Table}
    {cells : List Cells} {cols : List PhysicalColumn} (wire : Physical.Wire framing table cells cols)
    (ok : Supported cols) :
    let scan := Ordered.ofColumns table.numRows cols (Ordered.wire_aligned wire)
    let kinds := cells.map Cells.kind
    Ordered.relation (kbytesOctets input) scan ∧
      ∃ flat vs, Columns table.numRows cols flat.fields vs ∧
        Category.Wire framing table kinds vs flat ∧ Agrees scan flat ∧
        Lattice.V1Point input flat ∧ Category.readFile framing = .ok (table, kinds, flat) :=
  Proofs.Formats.Feather.Lattice.Lossless.Primitive.of_wire wire ok

/-- The transpose is rectangular with the original dimensions. Each cell
is at its original row and column, including nulls and repeated values. -/
theorem agrees_shape {scan : Ordered.Observation} {flat : V2.FlatTable} (h : Agrees scan flat) :
    Supported (Ordered.toColumns scan) ∧ flat.fields.length = scan.schema.width ∧
      flat.rows.length = scan.rowCount ∧
      ∃ vs, Columns scan.rowCount (Ordered.toColumns scan) flat.fields vs ∧
        vs.length = flat.fields.length ∧
        ∀ r (hr : r < flat.rows.length),
          flat.rows[r].length = flat.fields.length ∧
            ∀ i (hi : i < vs.length), flat.rows[r][i]? = vs[i][r]? :=
  Proofs.Formats.Feather.Lattice.Lossless.Primitive.agrees_shape h

/-- The common logical view loses no ordered physical columns or row count
on this overlap. In particular, two agreeing views of one scan are equal. -/
theorem agrees_eq_iff {a b : Ordered.Observation} {x y : V2.FlatTable}
    (left : Agrees a x) (right : Agrees b y) :
    x = y ↔ a.rowCount = b.rowCount ∧ Ordered.toColumns a = Ordered.toColumns b :=
  Proofs.Formats.Feather.Lattice.Lossless.Primitive.agrees_eq_iff left right

/-- For scans in the independent octet relation, equality of the common
logical tables is equivalent to equality of the entire scans. -/
theorem eq_iff_scan_eq {a b : Ordered.Observation} {bytes other : Silmaril.Formats.Bytes} {x y : V2.FlatTable}
    (ha : Ordered.relation bytes a) (hb : Ordered.relation other b)
    (left : Agrees a x) (right : Agrees b y) : x = y ↔ a = b :=
  Proofs.Formats.Feather.Lattice.Lossless.Primitive.eq_iff_scan_eq ha hb left right

/-- Exact criterion for a logical table to represent the witnessed Scan.
The support condition rules out the categorical reader’s label projection. -/
theorem agrees_iff_read {input : KBytes} {framing : LegacyFraming input} {table : V1.Table}
    {cells : List Cells} {cols : List PhysicalColumn} (wire : Physical.Wire framing table cells cols)
    (flat : V2.FlatTable) :
    Agrees (Ordered.ofColumns table.numRows cols (Ordered.wire_aligned wire)) flat ↔
      Supported cols ∧ Category.readFile framing = .ok (table, cells.map Cells.kind, flat) :=
  Proofs.Formats.Feather.Lattice.Lossless.Primitive.agrees_iff_read wire flat

/-- Independent V1 and mixed-codec V2 files have equal flat observations
exactly when the V1 scan agrees with the flattened V2 fields and rows.
The two points use their respective file octets. -/
theorem mixed_agreement {v1 v2 : KBytes} {framing : LegacyFraming v1} {table : V1.Table}
    {cells : List Cells} {cols : List PhysicalColumn} (wire : Physical.Wire framing table cells cols)
    (ok : Supported cols) {limits : V2.Mixed.Limits} {batches : V2.AbstractTable}
    (member : V2.Mixed.Rel limits v2 batches) :
    let scan := Ordered.ofColumns table.numRows cols (Ordered.wire_aligned wire)
    Lattice.v2Relation limits (kbytesOctets v2) batches.flatten ∧
      ∃ flat, Lattice.v1Relation (kbytesOctets v1) flat ∧
        Category.readFile framing = .ok (table, cells.map Cells.kind, flat) ∧
        (flat = batches.flatten ↔ Agrees scan batches.flatten) :=
  Proofs.Formats.Feather.Lattice.Lossless.Primitive.mixed_agreement wire ok member

/-- Matching independent witnesses give both lattice memberships and both
actual reader results. The uncompressed V2 reader also checks aggregate
row and cell limits. Its result retains the original record boundaries. -/
theorem uncompressed_agreement {v1 v2 : KBytes} {framing : LegacyFraming v1} {table : V1.Table}
    {cells : List Cells} {cols : List PhysicalColumn} (wire : Physical.Wire framing table cells cols)
    {limits : V2.Mixed.Limits} {batches : V2.AbstractTable}
    (member : V2.Rel limits.observation v2 batches)
    (rows : batches.rowCount ≤ limits.observation.totalRows)
    (size : batches.fields.length * batches.rowCount ≤ limits.observation.totalCells)
    (agree : Agrees (Ordered.ofColumns table.numRows cols (Ordered.wire_aligned wire)) batches.flatten) :
    Lattice.v1Relation (kbytesOctets v1) batches.flatten ∧
      Lattice.v2Relation limits (kbytesOctets v2) batches.flatten ∧
      Category.readFile framing = .ok (table, cells.map Cells.kind, batches.flatten) ∧
      Arrow.FileReader.readRows limits.observation v2 = .ok ⟨batches.fields, batches.batches⟩ :=
  Proofs.Formats.Feather.Lattice.Lossless.Primitive.uncompressed_agreement wire member rows size agree

end Silmaril.Formats.Feather.Lattice.Lossless.Primitive
