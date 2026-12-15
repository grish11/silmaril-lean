module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.File

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes

open Silmaril.Relational
open DeltaPage.V2Bytes (policy decodePage)

variable {l : Limits} {r : Root}

/-- Checked snapshot, original bindings and exact slots of every footer group and leaf. -/
theorem File.read_columns (f : File l r) :
    ∃ s, Snapshot.check (Failure := Error) l.snapshot f.bytes = .ok s ∧
      s.bytes = f.bytes ∧ s.footer = f.footer ∧ s.metadata = f.metadata ∧
      ∃ bs, bindLeaves s f.schema = .ok bs ∧ (∀ i, (bs i).columnOrdinal = i.val) ∧
        ∀ j (hj : j < f.groups.length) i,
          FlatColumn.readColumn (bs i) l.column policy (decodePage l.delta (f.schema.kind i).2) j =
            .ok (f.groups[j].values i) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.columns f

/-- Batch sizes and their combined row count agree with the signed footer counts. -/
theorem File.counts (f : File l r) :
    f.groups.map (·.rowCount) = f.metadata.rowGroups.map (·.numRows.toNat) ∧
      f.metadata.numRows = (f.denote.rows.length : Int) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.counts f

/-- One exact batch per original group, and the corresponding flattened ordered table. -/
theorem File.readAll_eos (f : File l r) :
    readAll l f.schema f.bytes = .ok ⟨f.schema, ⟨f.groups, .eos⟩⟩ ∧
      (readAll l f.schema f.bytes).collect = .ok ⟨f.denote, .eos⟩ :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.events f

/-- The original mask of every required leaf contains only present slots. -/
theorem File.required (f : File l r) (g : Scan.Columns f.schema Cell) (mem : g ∈ f.groups)
    (i : Fin f.schema.width) (req : (f.schema.kind i).2 = .required)
    (v : Option Bytes) (hv : v ∈ g.values i) : v.isSome :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.required f g mem i req v hv

/-- Zero rows erase all cuts when flattened. The event stream has no batches
exactly when the footer has no groups, even if every group has zero rows. -/
theorem File.empty (f : File l r) :
    (readAll l f.schema f.bytes = .ok ⟨f.schema, ⟨[], .eos⟩⟩ ↔ f.metadata.rowGroups = []) ∧
    (f.denote.rows = [] ↔ f.metadata.numRows = 0) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.empty f

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes
