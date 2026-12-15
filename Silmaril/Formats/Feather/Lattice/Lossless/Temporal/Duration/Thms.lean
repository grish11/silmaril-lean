module

public import Silmaril.Formats.Feather.Lattice.Lossless.Temporal.Duration.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed.Dispatch.Thms
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Temporal.Duration.Agreement
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Temporal.Duration.Read

/-! Ordered logical equality under independent heterogeneous file witnesses.
The native table retains every cut. The Scan concatenates the slots
without any unit conversion or identification with V1. -/

public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.Temporal.Duration

open Silmaril.Relational
open V2.Temporal.Duration.Mixed
open V2.Temporal.Date64.Mixed.Dispatch (Limits)

variable {fs gs : List Field} {bs ds : List File.Batch} {x y : Observation}

/-- Positional type and length evidence suffices even with repeated
names, no batches, or zero rows. Present Time and DATE64 slots must be valid. -/
theorem representable (shape : ∀ b ∈ bs, List.Forall₂ (Fits b.rows) fs b.values ∧ b.valid) :
    ∃! x, Represents fs bs x :=
  Proofs.Formats.Feather.Lattice.Lossless.Temporal.Duration.representable shape

/-- Ordered field descriptors, height and ordered typed slots completely
determine equality. Height matters even when there are no columns. -/
theorem same_iff (a : Represents fs bs x) (b : Represents gs ds y) :
    x = y ↔ fs = gs ∧ height bs = height ds ∧ flat fs bs = flat fs ds :=
  Proofs.Formats.Feather.Lattice.Lossless.Temporal.Duration.same_iff a b

variable {limits : Limits} {input : KBytes} {ix : File.Index} {es : List Dispatch.Entry}

/-- For an independently witnessed file the read retains the schema
and all cuts. Its Scan recovers exactly the original tagged slots. -/
theorem read_native {out : File.Table} (w : Dispatch.FileAt limits input ix es)
    (r : Dispatch.read limits input = .ok out) :
    out.fields = ix.fields ∧ out.batches.map Result.rowCount = es.map (fun e => e.batch.rows) ∧
      ∀ x, Native out x ↔ Represents ix.fields (es.map Dispatch.Entry.batch) x :=
  Proofs.Formats.Feather.Lattice.Lossless.Temporal.Duration.read_native w r

/-- Derive actual native success and unique representation without a
parser or decoder premise. All fields of this reader are nullable by construction. -/
theorem admitted_iff (w : Dispatch.FileAt limits input ix es) :
    (∃ out, Dispatch.read limits input = .ok out ∧ ∃! x, Native out x) ↔
      Admitted limits input ix es :=
  Proofs.Formats.Feather.Lattice.Lossless.Temporal.Duration.admitted_iff w

/-- Native results may have different codec choices and batch sizes,
including inserted empty batches. Only the logical table is compared. -/
theorem files_same_iff {other : Limits} {data : KBytes} {jx : File.Index}
    {entries : List Dispatch.Entry} {a b : File.Table}
    (w : Dispatch.FileAt limits input ix es) (v : Dispatch.FileAt other data jx entries)
    (ra : Dispatch.read limits input = .ok a) (rb : Dispatch.read other data = .ok b)
    (hx : Native a x) (hy : Native b y) :
    let left := es.map Dispatch.Entry.batch
    let right := entries.map Dispatch.Entry.batch
    x = y ↔ ix.fields = jx.fields ∧ height left = height right ∧
      flat ix.fields left = flat ix.fields right :=
  same_iff (((read_native w ra).2.2 x).mp hx) (((read_native v rb).2.2 y).mp hy)

/-- Exactly when two independently witnessed files both read and
share one Scan. Limits, codecs and cuts can differ between files. -/
theorem common_iff {other : Limits} {data : KBytes} {jx : File.Index} {entries : List Dispatch.Entry}
    (w : Dispatch.FileAt limits input ix es) (v : Dispatch.FileAt other data jx entries) :
    let left := es.map Dispatch.Entry.batch
    let right := entries.map Dispatch.Entry.batch
    (∃ a b x, Dispatch.read limits input = .ok a ∧ Dispatch.read other data = .ok b ∧
      Native a x ∧ Native b x) ↔
      Admitted limits input ix es ∧ Admitted other data jx entries ∧
      ix.fields = jx.fields ∧ height left = height right ∧ flat ix.fields left = flat ix.fields right :=
  Proofs.Formats.Feather.Lattice.Lossless.Temporal.Duration.common_iff w v

/-- The projected schema copies the name and full type at each selected
position. All its cells survive in order, and zero width retains height. -/
theorem projection {rows : Scan.Table (schema fs) Value}
    (h : Represents fs bs ⟨schema fs, rows⟩) (p : Scan.Projection (schema fs)) :
    (p.project rows).length = height bs ∧
      ∀ i, (AlignedColumns.ofRows (p.project rows)).values i = flat fs bs (p.index i) :=
  Proofs.Formats.Feather.Lattice.Lossless.Temporal.Duration.projection h p

/-- Equal tables remain equal under the same checked positions, in
any order and with any multiplicity. -/
theorem project_eq (same : x = y) (p : Scan.Projection x.schema) (q : Scan.Projection y.schema)
    (positions : List.ofFn (fun i => (p.index i).val) = List.ofFn (fun i => (q.index i).val)) :
    (⟨p.schema, p.project x.rows⟩ : Observation) = ⟨q.schema, q.project y.rows⟩ :=
  Proofs.Formats.Feather.Lattice.Lossless.Temporal.Duration.project_eq same p q positions

/-- Duration slots require the exact tag and unit even when all slots
are null. There is no range check or conversion on the signed words. -/
theorem duration_slots_iff (u : V2.Temporal.Duration.TimeUnit) (raw : Raw) (xs : V2.Temporal.Duration.Counts) :
    slots? (.duration u) raw = some xs ↔ raw = .duration u xs :=
  Proofs.Formats.Feather.Lattice.Lossless.Temporal.Duration.duration_slots_iff u raw xs

/-- Identical signed 64-bit counts under distinct Duration units yield
distinct observations, even for zero rows. -/
theorem duration_distinct (name : String) {u v : V2.Temporal.Duration.TimeUnit} (units : u ≠ v)
    (xs : V2.Temporal.Duration.Counts) :
    ∃ x y, Represents [⟨name, .duration u⟩] [⟨xs.length, [.duration u xs]⟩] x ∧
      Represents [⟨name, .duration v⟩] [⟨xs.length, [.duration v xs]⟩] y ∧ x ≠ y :=
  Proofs.Formats.Feather.Lattice.Lossless.Temporal.Duration.duration_distinct name units xs

end Silmaril.Formats.Feather.Lattice.Lossless.Temporal.Duration
