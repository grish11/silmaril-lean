module

public import Silmaril.Formats.Feather.Lattice.Lossless.Ordered.Defs
public import Silmaril.Formats.Feather.V1.Canonical.Defs
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Ordered

public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.Ordered

open Silmaril.Relational
open V1
open V1.Physical (Cells PhysicalColumn)

/-- All four physical column kinds have exactly one payload slot per row. -/
theorem wire_aligned {input : KBytes} {framing : LegacyFraming input} {table : V1.Table}
    {cells : List Cells} {cols : List PhysicalColumn} (wire : Physical.Wire framing table cells cols) :
    Aligned table.numRows cols :=
  Proofs.Formats.Feather.Lattice.Lossless.Ordered.wire_aligned wire

/-- Transposition preserves row count even at width zero. -/
theorem rowCount_ofColumns {n : Nat} {cols : List PhysicalColumn} (h : Aligned n cols) :
    (ofColumns n cols h).rowCount = n :=
  Proofs.Formats.Feather.Lattice.Lossless.Ordered.rowCount_ofColumns h

/-- At every position the schema retains the original label and feature.
Reading that position down the row list gives the exact nullable payload. -/
theorem column_ofColumns {n : Nat} {cols : List PhysicalColumn} (h : Aligned n cols)
    (i : Fin cols.length) :
    let obs := ofColumns n cols h
    obs.schema.kind i = (((cols.get i).name, (cols.get i).type), feature (cols.get i).cells) ∧
      obs.rows.map (fun row => row i) = payload (cols.get i).cells :=
  Proofs.Formats.Feather.Lattice.Lossless.Ordered.column_ofColumns h i

/-- Recover every physical column, in order, from the schema and rows. -/
theorem toColumns_ofColumns {n : Nat} {cols : List PhysicalColumn} (h : Aligned n cols) :
    toColumns (ofColumns n cols h) = cols :=
  Proofs.Formats.Feather.Lattice.Lossless.Ordered.toColumns_ofColumns h

/-- No two distinct physical observations or row counts have the same
shared table. No distinctness condition on field names is needed. -/
theorem ofColumns_inj {n m : Nat} {xs ys : List PhysicalColumn}
    (hx : Aligned n xs) (hy : Aligned m ys) :
    ofColumns n xs hx = ofColumns m ys hy ↔ n = m ∧ xs = ys :=
  Proofs.Formats.Feather.Lattice.Lossless.Ordered.ofColumns_inj hx hy

/-- The shared octets determine at most one ordered table. -/
theorem relation_lawful : FormatRelation.Lawful relation :=
  Proofs.Formats.Feather.Lattice.Lossless.Ordered.relation_lawful

/-- The shared table has the metadata dimensions. The physical reader
returns its reconstructed columns. The canonical reader returns the same
columns exactly when the written buffers have zero padding. -/
theorem of_wire {input : KBytes} {framing : LegacyFraming input} {table : V1.Table}
    {cells : List Cells} {cols : List PhysicalColumn} (wire : Physical.Wire framing table cells cols) :
    let obs := ofColumns table.numRows cols (wire_aligned wire)
    relation (kbytesOctets input) obs ∧
      obs.schema.width = table.columns.length ∧ obs.rowCount = table.numRows ∧
      Physical.readFile framing = .ok (toColumns obs) ∧
      (Canonical.readFile framing = .ok (toColumns obs) ↔
        ∀ b ∈ Canonical.fileBuffers input Int32.dataStart table.columns (cells.map Cells.kind),
          Canonical.ZeroPadded input b) :=
  Proofs.Formats.Feather.Lattice.Lossless.Ordered.of_wire wire

/-- On any well-formed byte tree the shared relation is exactly the image
of the independent mixed FEA1 wire relation on that tree. No reader result
or structural equality of byte trees is required. -/
theorem relation_iff {input : KBytes} (wf : input.wf = true) (obs : Observation) :
    relation (kbytesOctets input) obs ↔
      ∃ (framing : LegacyFraming input) (table : V1.Table) (cells : List Cells)
        (cols : List PhysicalColumn) (wire : Physical.Wire framing table cells cols),
        obs = ofColumns table.numRows cols (wire_aligned wire) :=
  Proofs.Formats.Feather.Lattice.Lossless.Ordered.relation_iff wf obs

end Silmaril.Formats.Feather.Lattice.Lossless.Ordered
