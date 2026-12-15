module

public import Silmaril.Formats.Feather.Lattice.Lossless.Temporal.MixedDay.Thms
public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Dispatch.File.Thms
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Temporal.MixedDay.Dispatch.Agreement
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Temporal.MixedDay.Dispatch.Projection

/-! The existing positional Scan on the all-nullable MixedDay overlap.
Each IPC V5 record may be plain, BUFFER/LZ4_FRAME or BUFFER/ZSTD within
the dispatched reader's limits. Scan concatenates the typed columns.
Native file reads keep one batch per block, including zero-row batches. -/

public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.Temporal.MixedDay.Dispatch

open Silmaril.Relational
open V2.Temporal.MixedDay.Dispatch (Limits)
open V2.Temporal.MixedDay.Dispatch.File (FileAt SourcesFit)
open Arrow.MixedFlat.Timestamp (Stream)
open V1.Physical (PhysicalColumn)

variable {limits : Limits} {input : KBytes} {schema : Arrow.SchemaReader.Schema} {storage : Stream}

/-- Logical representability depends on field nullability. Compactness
of the compressed byte trees only enters the native read conclusions. -/
theorem representable (w : FileAt limits input schema storage) :
    (∃! obs, Represents schema storage obs) ↔ ∀ f ∈ schema.fields, f.nullable = true :=
  Proofs.Formats.Feather.Lattice.Lossless.Temporal.MixedDay.Dispatch.representable w

/-- Native success recovers independent membership. Every field must
be nullable for a unique Scan, even if the file has no batches. -/
theorem read_representable {result : V2.Temporal.MixedDay.Reader.Result}
    (h : V2.Temporal.MixedDay.Dispatch.File.read limits input = .ok result) :
    (∃! obs, Represents result.schema result.storage obs) ↔ ∀ f ∈ result.schema.fields, f.nullable = true := by
  obtain ⟨w, _⟩ := V2.Temporal.MixedDay.Dispatch.File.read_iff.mp h
  exact representable w

/-- Both reads follow from independent membership and the V2 tree
condition. The V1 Scan agrees exactly at equal height and equal
positional columns, including day tags, timestamp units and zones. -/
theorem agreement {a : KBytes} {framing : V1.LegacyFraming a} {table : V1.Table}
    {cells : List V1.Physical.Cells} {cs : List PhysicalColumn}
    (v1 : V1.Physical.Wire framing table cells cs)
    (w : FileAt limits input schema storage) (fits : SourcesFit limits input schema w.blocks)
    (nullable : ∀ f ∈ schema.fields, f.nullable = true) :
    let x := Ordered.ofColumns table.numRows cs (Ordered.wire_aligned v1)
    Ordered.relation (Relational.kbytesOctets a) x ∧
      V1.Physical.readFile framing = .ok (Ordered.toColumns x) ∧
      V2.Temporal.MixedDay.Dispatch.File.read limits input = .ok ⟨schema, storage⟩ ∧
      ∃! y, Represents schema storage y ∧
        (x = y ↔ table.numRows = rowCount storage ∧ Columns schema storage cs) :=
  Proofs.Formats.Feather.Lattice.Lossless.Temporal.MixedDay.Dispatch.agreement v1 w fits nullable

/-- Compare another represented stream with a witnessed file. The
second stream must realize the first Scan's tagged columns and height.
The criterion imposes no equality of codecs or batch cuts. -/
theorem same_iff {other : Arrow.SchemaReader.Schema} {more : Stream} {x y : Ordered.Observation}
    (a : Represents other more x) (b : Represents schema storage y)
    (w : FileAt limits input schema storage) (nullable : ∀ f ∈ schema.fields, f.nullable = true) :
    x = y ↔ rowCount more = rowCount storage ∧ Columns schema storage (Ordered.toColumns x) :=
  Proofs.Formats.Feather.Lattice.Lossless.Temporal.MixedDay.Dispatch.same_iff a b w nullable

/-- Every projected position retains the selected source field and
its ordered nullable slots. Empty projections retain the full height. -/
theorem projection {x : Ordered.Observation} (rep : Represents schema storage x) (p : Scan.Projection x.schema) :
    let y : Ordered.Observation := ⟨p.schema, p.project x.rows⟩
    y.rowCount = rowCount storage ∧ y.schema.width = p.width ∧
      ∀ i : Fin p.width, ∃ src c,
        schema.fields[(p.index i).val]? = some src ∧
          (Ordered.toColumns y)[i.val]? = some c ∧ ColumnAt storage.batches (p.index i).val src c :=
  Proofs.Formats.Feather.Lattice.Lossless.Temporal.MixedDay.Dispatch.projection rep p

/-- Equal shared tables give equal projected schemas and ordered rows
for the same list of positions, with arbitrary order and repetition. -/
theorem project_eq {x y : Ordered.Observation} (same : x = y)
    (p : Scan.Projection x.schema) (q : Scan.Projection y.schema)
    (positions : List.ofFn (fun i => (p.index i).val) = List.ofFn (fun i => (q.index i).val)) :
    (⟨p.schema, p.project x.rows⟩ : Ordered.Observation) = ⟨q.schema, q.project y.rows⟩ :=
  Proofs.Formats.Feather.Lattice.Lossless.Temporal.MixedDay.Dispatch.project_eq same p q positions

end Silmaril.Formats.Feather.Lattice.Lossless.Temporal.MixedDay.Dispatch
