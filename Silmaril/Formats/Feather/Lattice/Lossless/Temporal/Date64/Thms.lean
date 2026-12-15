module

public import Silmaril.Formats.Feather.Lattice.Lossless.Temporal.Date64.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Dispatch.Thms
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Temporal.Date64.Agreement
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Temporal.Date64.Read

/-! Logical equivalence within the independently witnessed mixed IPC
profile. No conversion to the V1 carrier is implicit. Whole signed
DATE64 days range from -106751991167 to 106751991167. A comparison
via DATE32 would additionally need each present quotient in
[-2147483648, 2147483647]. See `DateInterop.Date32.ofEpochDay?_isSome_iff`
and `DateInterop.Date64.ofEpochDay?_isSome_iff`. -/

public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.Temporal.Date64

open Silmaril.Relational
open V2.Temporal.Date64.Mixed

variable {fs gs : List Arrow.SchemaReader.Field} {bs ds : List File.Batch} {x y : Observation}

/-- Positional type and length evidence suffices even with repeated
names, no batches, or zero rows. Present DATE64 words must be whole days. -/
theorem representable (nullable : ∀ f ∈ fs, f.nullable = true)
    (shape : ∀ b ∈ bs, List.Forall₂ (Fits b.rows) fs b.values ∧ Aligned b.values) :
    ∃! x, Represents fs bs x :=
  Proofs.Formats.Feather.Lattice.Lossless.Temporal.Date64.representable nullable shape

/-- Ordered field descriptors, height and ordered typed slots completely
determine equality. Height matters even when there are no columns. -/
theorem same_iff (a : Represents fs bs x) (b : Represents gs ds y) :
    x = y ↔ fs = gs ∧ height bs = height ds ∧ flat fs bs = flat fs ds :=
  Proofs.Formats.Feather.Lattice.Lossless.Temporal.Date64.same_iff a b

variable {limits : Dispatch.Limits} {input : KBytes} {ix : File.Index} {es : List Dispatch.Entry}

/-- For an independently witnessed file the read retains the schema
and all cuts. Its Scan recovers exactly the original tagged slots. -/
theorem read_native {out : File.Table} (w : Dispatch.FileAt limits input ix es)
    (r : Dispatch.read limits input = .ok out) :
    out.schema = ix.schema ∧ out.batches.map Result.rowCount = es.map (fun e => e.batch.rows) ∧
      ∀ x, Native out x ↔ Represents ix.schema.fields (es.map Dispatch.Entry.batch) x :=
  Proofs.Formats.Feather.Lattice.Lossless.Temporal.Date64.read_native w r

/-- Derive actual native success and unique representation without a
parser or decoder premise. Scan adds the requirement that all fields be nullable. -/
theorem admitted_iff (w : Dispatch.FileAt limits input ix es) :
    (∃ out, Dispatch.read limits input = .ok out ∧ ∃! x, Native out x) ↔
      File.Budget limits.observation ix (Dispatch.totalRows es) ∧
      (∀ e ∈ es, Dispatch.LocalFits limits input e) ∧
      (∀ e ∈ es, Aligned e.batch.values) ∧ (∀ f ∈ ix.schema.fields, f.nullable = true) :=
  Proofs.Formats.Feather.Lattice.Lossless.Temporal.Date64.admitted_iff w

/-- Native results may have different codec choices and batch sizes,
including inserted empty batches. Only the logical table is compared. -/
theorem files_same_iff {other : Dispatch.Limits} {data : KBytes} {jx : File.Index}
    {entries : List Dispatch.Entry} {a b : File.Table}
    (w : Dispatch.FileAt limits input ix es) (v : Dispatch.FileAt other data jx entries)
    (ra : Dispatch.read limits input = .ok a) (rb : Dispatch.read other data = .ok b)
    (hx : Native a x) (hy : Native b y) :
    let left := es.map Dispatch.Entry.batch
    let right := entries.map Dispatch.Entry.batch
    x = y ↔ ix.schema.fields = jx.schema.fields ∧ height left = height right ∧
      flat ix.schema.fields left = flat ix.schema.fields right :=
  same_iff (((read_native w ra).2.2 x).mp hx) (((read_native v rb).2.2 y).mp hy)

/-- The projected schema copies the name and full type at each selected
position. All its cells survive in order, and zero width retains height. -/
theorem projection {rows : Scan.Table (schema fs) Value}
    (h : Represents fs bs ⟨schema fs, rows⟩) (p : Scan.Projection (schema fs)) :
    (p.project rows).length = height bs ∧
      ∀ i, (AlignedColumns.ofRows (p.project rows)).values i = flat fs bs (p.index i) :=
  Proofs.Formats.Feather.Lattice.Lossless.Temporal.Date64.projection h p

/-- Equal tables remain equal under the same checked positions, in
any order and with any multiplicity. -/
theorem project_eq (same : x = y) (p : Scan.Projection x.schema) (q : Scan.Projection y.schema)
    (positions : List.ofFn (fun i => (p.index i).val) = List.ofFn (fun i => (q.index i).val)) :
    (⟨p.schema, p.project x.rows⟩ : Observation) = ⟨q.schema, q.project y.rows⟩ :=
  Proofs.Formats.Feather.Lattice.Lossless.Temporal.Date64.project_eq same p q positions

end Silmaril.Formats.Feather.Lattice.Lossless.Temporal.Date64
