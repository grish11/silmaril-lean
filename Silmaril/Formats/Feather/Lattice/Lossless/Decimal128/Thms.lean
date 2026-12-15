module

public import Silmaril.Formats.Feather.Lattice.Lossless.Decimal128.Defs
public import Silmaril.Formats.Feather.V2.Decimal128.Mixed.Dispatch.Thms
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Decimal128.Agreement
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Decimal128.Read

/-! Ordered logical equality under independent heterogeneous file witnesses.
The native table retains every cut. The Scan concatenates the slots
without rescaling decimal coefficients or erasing type parameters. -/

public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.Decimal128

open Silmaril.Relational
open V2.Decimal128.Mixed
open V2.Temporal.Date64.Mixed.Dispatch (Limits)

variable {fs gs : List Field} {bs ds : List File.Batch} {x y : Observation}

/-- Positional type and length evidence suffices even with repeated
names, no batches, or zero rows. Present Time and DATE64 slots must be valid. -/
theorem representable (shape : ∀ b ∈ bs, List.Forall₂ (Shape b.rows) fs b.values ∧ b.valid .physical) :
    ∃! x, Represents fs bs x :=
  Proofs.Formats.Feather.Lattice.Lossless.Decimal128.representable shape

/-- Ordered field descriptors, height and ordered typed slots completely
determine equality. Height matters even when there are no columns. -/
theorem same_iff (a : Represents fs bs x) (b : Represents gs ds y) :
    x = y ↔ fs = gs ∧ height bs = height ds ∧ flat fs bs = flat fs ds :=
  Proofs.Formats.Feather.Lattice.Lossless.Decimal128.same_iff a b

variable {mode : File.Mode} {limits : Limits} {input : KBytes} {ix : File.Index} {es : List Dispatch.Entry}

/-- For an independently witnessed file the read retains the schema
and all cuts. Its Scan recovers exactly the original tagged slots. -/
theorem read_native {out : File.Table} (w : Dispatch.FileAt limits input ix es)
    (r : Dispatch.read mode limits input = .ok out) :
    out.fields = ix.fields ∧ out.batches.map Result.rowCount = es.map (fun e => e.batch.rows) ∧
      ∀ x, Native out x ↔ Represents ix.fields (es.map Dispatch.Entry.batch) x :=
  Proofs.Formats.Feather.Lattice.Lossless.Decimal128.read_native w r

/-- Derive actual native success and unique representation without a
parser or decoder premise. All fields of this reader are nullable by construction. -/
theorem admitted_iff (w : Dispatch.FileAt limits input ix es) :
    (∃ out, Dispatch.read mode limits input = .ok out ∧ ∃! x, Native out x) ↔
      Admitted mode limits input ix es :=
  Proofs.Formats.Feather.Lattice.Lossless.Decimal128.admitted_iff w

/-- For the same evidence, the additional gate bounds only present decimal coefficients. -/
theorem checked_admission :
    Admitted .checked limits input ix es ↔ Admitted .physical limits input ix es ∧
      ∀ e ∈ es, ∀ v ∈ e.batch.values, V2.Decimal128.Mixed.Fits v :=
  Proofs.Formats.Feather.Lattice.Lossless.Decimal128.checked_admission

/-- Equivalently, check precision on each entire typed column after concatenation. -/
theorem checked_flat_iff (w : Dispatch.FileAt limits input ix es) :
    Admitted .checked limits input ix es ↔ Admitted .physical limits input ix es ∧
      ∀ i : Fin ix.fields.length,
        InPrecision ix.fields[i].kind (flat ix.fields (es.map Dispatch.Entry.batch) i) :=
  Proofs.Formats.Feather.Lattice.Lossless.Decimal128.checked_flat_iff w

/-- After both physical admissions, equal typed Scans have the same
precision verdict even when native cuts and codecs differ. -/
theorem checked_agree {other : Limits} {data : KBytes} {jx : File.Index} {entries : List Dispatch.Entry}
    (w : Dispatch.FileAt limits input ix es) (v : Dispatch.FileAt other data jx entries)
    (left : Admitted .physical limits input ix es) (right : Admitted .physical other data jx entries)
    {x : Observation} (a : Represents ix.fields (es.map Dispatch.Entry.batch) x)
    (b : Represents jx.fields (entries.map Dispatch.Entry.batch) x) :
    Admitted .checked limits input ix es ↔ Admitted .checked other data jx entries :=
  Proofs.Formats.Feather.Lattice.Lossless.Decimal128.checked_agree w v left right a b

/-- A checked success gives the identical physical table, including its cuts,
and a unique shared Scan. Physical success alone need not pass precision. -/
theorem checked_native {out : File.Table} (w : Dispatch.FileAt limits input ix es)
    (h : Dispatch.read .checked limits input = .ok out) :
    Dispatch.read .physical limits input = .ok out ∧ ∃! x, Native out x :=
  Proofs.Formats.Feather.Lattice.Lossless.Decimal128.checked_native w h

/-- Native results may have different codec choices and batch sizes,
including inserted empty batches. Only the logical table is compared. -/
theorem files_same_iff {rightMode : File.Mode} {other : Limits} {data : KBytes} {jx : File.Index}
    {entries : List Dispatch.Entry} {a b : File.Table}
    (w : Dispatch.FileAt limits input ix es) (v : Dispatch.FileAt other data jx entries)
    (ra : Dispatch.read mode limits input = .ok a) (rb : Dispatch.read rightMode other data = .ok b)
    (hx : Native a x) (hy : Native b y) :
    let left := es.map Dispatch.Entry.batch
    let right := entries.map Dispatch.Entry.batch
    x = y ↔ ix.fields = jx.fields ∧ height left = height right ∧
      flat ix.fields left = flat ix.fields right :=
  same_iff (((read_native w ra).2.2 x).mp hx) (((read_native v rb).2.2 y).mp hy)

/-- Exactly when two independently witnessed files both read and
share one Scan. Modes, limits, codecs and cuts can differ between files. -/
theorem common_iff {rightMode : File.Mode} {other : Limits} {data : KBytes} {jx : File.Index} {entries : List Dispatch.Entry}
    (w : Dispatch.FileAt limits input ix es) (v : Dispatch.FileAt other data jx entries) :
    let left := es.map Dispatch.Entry.batch
    let right := entries.map Dispatch.Entry.batch
    (∃ a b x, Dispatch.read mode limits input = .ok a ∧ Dispatch.read rightMode other data = .ok b ∧
      Native a x ∧ Native b x) ↔
      Admitted mode limits input ix es ∧ Admitted rightMode other data jx entries ∧
      ix.fields = jx.fields ∧ height left = height right ∧ flat ix.fields left = flat ix.fields right :=
  Proofs.Formats.Feather.Lattice.Lossless.Decimal128.common_iff w v

/-- The projected schema copies the name and full type at each selected
position. All its cells survive in order, and zero width retains height. -/
theorem projection {rows : Scan.Table (schema fs) Value}
    (h : Represents fs bs ⟨schema fs, rows⟩) (p : Scan.Projection (schema fs)) :
    (p.project rows).length = height bs ∧
      ∀ i, (AlignedColumns.ofRows (p.project rows)).values i = flat fs bs (p.index i) :=
  Proofs.Formats.Feather.Lattice.Lossless.Decimal128.projection h p

/-- Equal tables remain equal under the same checked positions, in
any order and with any multiplicity. -/
theorem project_eq (same : x = y) (p : Scan.Projection x.schema) (q : Scan.Projection y.schema)
    (positions : List.ofFn (fun i => (p.index i).val) = List.ofFn (fun i => (q.index i).val)) :
    (⟨p.schema, p.project x.rows⟩ : Observation) = ⟨q.schema, q.project y.rows⟩ :=
  Proofs.Formats.Feather.Lattice.Lossless.Decimal128.project_eq same p q positions

/-- Only the exact decimal tag and parameter pair match. Time,
Duration, integer and other companion tags cannot match a decimal. -/
theorem decimal_slots_iff (u : V2.Decimal128.Parameters) (raw : Raw) (xs : V2.Decimal128.Coefficients) :
    slots? (.decimal u) raw = some xs ↔ raw = .decimal u xs :=
  Proofs.Formats.Feather.Lattice.Lossless.Decimal128.decimal_slots_iff u raw xs

/-- Equal coefficients under different precision or signed scale
yield distinct observations, even for zero rows or all-null slots. -/
theorem decimal_distinct (name : String) {u v : V2.Decimal128.Parameters} (different : u ≠ v)
    (xs : V2.Decimal128.Coefficients) :
    ∃ x y, Represents [⟨name, .decimal u⟩] [⟨xs.length, [.decimal u xs]⟩] x ∧
      Represents [⟨name, .decimal v⟩] [⟨xs.length, [.decimal v xs]⟩] y ∧ x ≠ y :=
  Proofs.Formats.Feather.Lattice.Lossless.Decimal128.decimal_distinct name different xs

end Silmaril.Formats.Feather.Lattice.Lossless.Decimal128
