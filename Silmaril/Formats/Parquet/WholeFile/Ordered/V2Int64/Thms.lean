module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Column
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.File

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64

variable {l : Limits} {xs : List (Option Int64)}

/-- The native column policy and callback accept all original frames at the bound ordinal. -/
theorem readColumn_wire {sn : Snapshot.Checked} {field : String × FlatColumn.Layout}
    (b : FlatColumn.Binding sn (selection field)) {j : Nat} {g : Footer.RowGroup} {c : Footer.ColumnChunk}
    (atGroup : sn.groupAt j = some g) (atColumn : g.columns[b.columnOrdinal]? = some c)
    (path : c.metadata.pathInSchema = [field.1]) (physical : c.metadata.physicalType = .int64)
    (bounds : Footer.ColumnBounds sn.footer.start c)
    (w : Chunk l sn.bytes field.2 g c.metadata xs) (rows : xs.length = g.numRows.toNat) :
    FlatColumn.readColumn b l.column policy (decode l field.2) j = .ok xs :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.column b atGroup atColumn path physical bounds w rows

/-- Strict snapshot, original bindings and exact slots of every footer group and leaf. -/
theorem File.read_columns (f : File l) :
    ∃ s, Snapshot.check (Failure := Error) l.snapshot f.bytes = .ok s ∧
      s.bytes = f.bytes ∧ s.footer = f.footer ∧ s.metadata = f.metadata ∧
      ∃ bs, bindLeaves s f.schema = .ok bs ∧ (∀ i, (bs i).columnOrdinal = i.val) ∧
        ∀ j (hj : j < f.groups.length) i,
          FlatColumn.readColumn (bs i) l.column policy (decode l (f.schema.kind i).2) j =
            .ok (f.groups[j].values i) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.source f

/-- Batch sizes and their combined row count agree with the signed footer counts. -/
theorem File.counts (f : File l) :
    f.groups.map (·.rowCount) = f.metadata.rowGroups.map (·.numRows.toNat) ∧
      f.metadata.numRows = (f.denote.rows.length : Int) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.counts f

/-- One exact batch per original group, and the corresponding flattened ordered table. -/
theorem File.readAll_eos (f : File l) :
    readAll l f.schema f.bytes = .ok ⟨f.schema, ⟨f.groups, .eos⟩⟩ ∧
      (readAll l f.schema f.bytes).collect = .ok ⟨f.denote, .eos⟩ :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.events f

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64
