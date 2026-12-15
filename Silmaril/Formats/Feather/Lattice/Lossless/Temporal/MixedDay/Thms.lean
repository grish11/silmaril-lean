module

public import Silmaril.Formats.Feather.Lattice.Lossless.Temporal.MixedDay.Defs
public import Silmaril.Formats.Feather.Lattice.Lossless.Ordered.Thms
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Temporal.MixedDay.Columns
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Temporal.MixedDay.Agreement

/-! Exact cross-version table comparison for the nullable mixed DAY profile.
The V2 read conclusions use the physical record fold and separate DATE
decodes on the original body. The top-level mixed binder excludes DATE. -/

public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.Temporal.MixedDay

open Arrow.MixedFlat.Timestamp (Stream)
open V1.Physical (PhysicalColumn)

variable {limits : Arrow.ObservationLimits} {input : KBytes}
  {schema : Arrow.SchemaReader.Schema} {storage : Stream}

/-- Width, row count and each positional column of the common Scan. -/
theorem observations {obs : Ordered.Observation} (h : Represents schema storage obs) :
    obs.rowCount = rowCount storage ∧ obs.schema.width = schema.fields.length ∧
      ∀ (i : Nat) (hi : i < schema.fields.length), ∃ c,
        (Ordered.toColumns obs)[i]? = some c ∧ ColumnAt storage.batches i schema.fields[i] c :=
  Proofs.Formats.Feather.Lattice.Lossless.Temporal.MixedDay.observations h

/-- The shared rows and schema determine the logical field descriptors,
including the date tag, units and zones even for empty columns. -/
theorem fields_eq {other : Arrow.SchemaReader.Schema} {more : Stream} {obs : Ordered.Observation}
    (a : Represents schema storage obs) (b : Represents other more obs) :
    schema.fields = other.fields :=
  Proofs.Formats.Feather.Lattice.Lossless.Temporal.MixedDay.fields_eq a b

/-- Equality with a given physical table is a positional, typed criterion. -/
theorem represents_iff {n : Nat} {cs : List PhysicalColumn} (h : Ordered.Aligned n cs) :
    Represents schema storage (Ordered.ofColumns n cs h) ↔ n = rowCount storage ∧ Columns schema storage cs :=
  Proofs.Formats.Feather.Lattice.Lossless.Temporal.MixedDay.represents_iff h

/-- Positional binding and one independent column witness per batch
suffice. The bodies may come from different compression modes. -/
theorem representable_columns
    (binding : List.Forall₂ V2.Temporal.MixedDay.Storage schema.fields storage.fields)
    (records : ∀ b ∈ storage.batches, ∃ (body : KBytes) (groups : List (Arrow.MixedFlat.Group b.rowCount)),
      V2.Temporal.ColumnsWire body storage.fields groups b.columns) :
    (∃! obs, Represents schema storage obs) ↔ ∀ f ∈ schema.fields, f.nullable = true :=
  Proofs.Formats.Feather.Lattice.Lossless.Temporal.MixedDay.representable_columns binding records

/-- For witnessed files the only additional restriction is nullability of
every field. Signed timestamp representability follows from the words. -/
theorem representable (w : V2.Temporal.MixedDay.FileAt limits input schema storage) :
    (∃! obs, Represents schema storage obs) ↔ ∀ f ∈ schema.fields, f.nullable = true :=
  Proofs.Formats.Feather.Lattice.Lossless.Temporal.MixedDay.representable w

/-- Each flattened DATE column comes from the same signed days as the
native per-batch date decoder. Null counts and original groups are retained. -/
theorem day_column (w : V2.Temporal.MixedDay.FileAt limits input schema storage)
    {obs : Ordered.Observation} (rep : Represents schema storage obs)
    {i : Nat} {name : String} (atDay : schema.fields[i]? = some ⟨name, true, .date .day⟩) :
    ∃ parts : List Date32.Days, List.Forall₂ (Piece .int32 i) storage.batches parts ∧
      (Ordered.toColumns obs)[i]? = some (Date32.column name parts.flatten) ∧
      ∀ j (hj : j < storage.batches.length),
        let b := w.blocks[j]'(w.records.length_eq.symm ▸ hj)
        ∃ (r : V2.Temporal.Metadata.RecordAt limits.ipc input storage.fields b storage.batches[j])
          (g : Arrow.MixedFlat.Group r.record.rowCount) (xs : Date32.Days),
          parts[j]? = some xs ∧ r.assignment.groups[i]? = some g ∧
          xs.countP Option.isNone = g.node.nullCount ∧
          Arrow.DateValues.decodeBatch limits.ipc .day ⟨8, 0, 0, true⟩
            ⟨r.record.rowCount, [g.node], g.buffers⟩
            (input.slice (b.offset + b.metadataLength) b.bodyLength) = .ok (Date32.civil xs) :=
  Proofs.Formats.Feather.Lattice.Lossless.Temporal.MixedDay.day_column w rep atDay

/-- Both versions read as witnessed. The V1 Scan equals the unique V2
table exactly when the aggregate height and every tagged column agree. -/
theorem agreement {a : KBytes} {framing : V1.LegacyFraming a} {table : V1.Table}
    {cells : List V1.Physical.Cells} {cs : List PhysicalColumn}
    (v1 : V1.Physical.Wire framing table cells cs)
    (v2 : V2.Temporal.MixedDay.FileAt limits input schema storage)
    (nullable : ∀ f ∈ schema.fields, f.nullable = true) :
    let x := Ordered.ofColumns table.numRows cs (Ordered.wire_aligned v1)
    Ordered.relation (Relational.kbytesOctets a) x ∧
      V1.Physical.readFile framing = .ok (Ordered.toColumns x) ∧
      V2.Temporal.Reads limits input storage.fields v2.span.start 0 (16 + v2.schemaSize)
        v2.blocks storage.batches ∧
      ∃! y, Represents schema storage y ∧
        (x = y ↔ table.numRows = rowCount storage ∧ Columns schema storage cs) :=
  Proofs.Formats.Feather.Lattice.Lossless.Temporal.MixedDay.agreement v1 v2 nullable

end Silmaril.Formats.Feather.Lattice.Lossless.Temporal.MixedDay
