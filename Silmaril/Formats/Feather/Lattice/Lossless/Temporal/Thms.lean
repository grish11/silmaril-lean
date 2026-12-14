module

public import Silmaril.Formats.Feather.Lattice.Lossless.Temporal.Defs
public import Silmaril.Formats.Feather.Lattice.Lossless.Ordered.Thms
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Temporal.Agreement

/-! Common ordered observations for independently witnessed mixed files.
The V2 read conclusion concerns native indexed records at file offsets. -/

public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.Temporal

open Arrow.MixedFlat.Timestamp (Field Kind Stream)
open V1.Physical (PhysicalColumn)

/-- All four units and both supported zone annotations survive the V1 adapter. -/
theorem annotation_roundtrip (m : ColumnarTimestamp.Arrow.Metadata)
    (zone : m.timezone = none ∨ m.timezone = some "UTC") :
    TimeSeriesTimestamp.FeatherV1.toArrowMetadata (annotation m) = .ok m :=
  Proofs.Formats.Feather.Lattice.Lossless.Temporal.annotation_roundtrip m zone

/-- At fixed kind, the signed or UTF-8 representation preserves every nullable slot. -/
theorem physical_inj (name : String) (k : Kind) : Function.Injective (physical name k) :=
  Proofs.Formats.Feather.Lattice.Lossless.Temporal.physical_inj name k

/-- On the overlap, equality preserves the full field descriptor and nullable
column, including units and zones even when all slots are null. -/
theorem physical_eq_iff {f g : Field} (hf : Supported f) (hg : Supported g)
    (xs : List (Option (Slot f.kind))) (ys : List (Option (Slot g.kind))) :
    physical f.name f.kind xs = physical g.name g.kind ys ↔
      f = g ∧ logical f.kind xs = logical g.kind ys :=
  Proofs.Formats.Feather.Lattice.Lossless.Temporal.physical_eq_iff hf hg xs ys

/-- Concatenation retains every row from every batch. -/
theorem aligned {t : Stream} {cs : List PhysicalColumn} (cols : Columns t cs) :
    Ordered.Aligned (rowCount t) cs :=
  Proofs.Formats.Feather.Lattice.Lossless.Temporal.aligned cols

/-- The Scan has the aggregate height, schema width and prescribed column
at each position. Repeated names require no disambiguation. -/
theorem observations {t : Stream} {obs : Ordered.Observation} (rep : Represents t obs) :
    obs.rowCount = rowCount t ∧ obs.schema.width = t.fields.length ∧
      ∀ (i : Nat) (hi : i < t.fields.length), ∃ c,
        (Ordered.toColumns obs)[i]? = some c ∧ ColumnAt t.batches (t.fields[i], i) c :=
  Proofs.Formats.Feather.Lattice.Lossless.Temporal.observations rep

/-- A given V1 Scan represents the V2 observation exactly when the explicit
row count and all typed columns match. -/
theorem represents_iff {t : Stream} {n : Nat} {cs : List PhysicalColumn}
    (h : Ordered.Aligned n cs) :
    Represents t (Ordered.ofColumns n cs h) ↔ n = rowCount t ∧ Columns t cs :=
  Proofs.Formats.Feather.Lattice.Lossless.Temporal.represents_iff h

/-- For a witnessed file, nullability is the only remaining condition.
Signed Int64 representability follows from the record words and validity bits. -/
theorem representable {limits : Arrow.ObservationLimits} {input : KBytes} {t : Stream}
    (w : V2.Temporal.WholeWire limits input t) :
    (∃! obs, Represents t obs) ↔ ∀ f ∈ t.fields, f.nullable = true :=
  Proofs.Formats.Feather.Lattice.Lossless.Temporal.representable w

/-- The common table is independent of the V2 membership witness. -/
theorem unique {limits : Arrow.ObservationLimits} {input : KBytes} {t u : Stream}
    {x y : Ordered.Observation} (left : V2.Temporal.Rel limits input t)
    (right : V2.Temporal.Rel limits input u) (hx : Represents t x) (hy : Represents u y) : x = y :=
  Proofs.Formats.Feather.Lattice.Lossless.Temporal.unique left right hx hy

/-- Both native observations follow from membership. Equality of the shared
tables is equivalent to positional agreement after flattening only the V2
record cuts. The native reads retain the original indexed batches. -/
theorem agreement {a b : KBytes} {framing : V1.LegacyFraming a} {table : V1.Table}
    {cells : List V1.Physical.Cells} {cs : List PhysicalColumn}
    {limits : Arrow.ObservationLimits} {t : Stream}
    (v1 : V1.Physical.Wire framing table cells cs) (v2 : V2.Temporal.WholeWire limits b t)
    (nullable : ∀ f ∈ t.fields, f.nullable = true) :
    let x := Ordered.ofColumns table.numRows cs (Ordered.wire_aligned v1)
    Ordered.relation (Relational.kbytesOctets a) x ∧
      V1.Physical.readFile framing = .ok (Ordered.toColumns x) ∧
      V2.Temporal.Reads limits b t.fields v2.span.start 0 (16 + v2.schemaSize)
        v2.footer.blocks t.batches ∧
      ∃! y, Represents t y ∧ (x = y ↔ table.numRows = rowCount t ∧ Columns t cs) :=
  Proofs.Formats.Feather.Lattice.Lossless.Temporal.agreement v1 v2 nullable

end Silmaril.Formats.Feather.Lattice.Lossless.Temporal
