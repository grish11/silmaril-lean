module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Compatible.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.File
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Layout.File

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Compatible

variable {l : Limits}

/-- The embedding preserves the file, record, cuts, observation and layout. -/
theorem ofStrict_preserves (f : V2Int64.File l) :
    (ofStrict f).bytes = f.bytes ∧ (ofStrict f).footer = f.footer ∧ (ofStrict f).metadata = f.metadata ∧
      (ofStrict f).schema = f.schema ∧ (ofStrict f).groups = f.groups ∧ (ofStrict f).denote = f.denote ∧
      ((ofStrict f).LocalLayout ↔ f.LocalLayout) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, Iff.rfl⟩

/-- Checked snapshot, original bindings and exact slots of every footer group and leaf. -/
theorem File.read_columns (f : File l) :
    ∃ s, Snapshot.check (Failure := Error) l.snapshot f.bytes = .ok s ∧
      s.bytes = f.bytes ∧ s.footer = f.footer ∧ s.metadata = f.metadata ∧
      ∃ bs, bindLeaves s f.schema = .ok bs ∧ (∀ i, (bs i).columnOrdinal = i.val) ∧
        ∀ j (hj : j < f.groups.length) i,
          FlatColumn.readColumn (bs i) l.column policy (decode l (f.schema.kind i).2) j =
            .ok (f.groups[j].values i) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Compatible.source f

/-- Batch sizes and their combined row count agree with the signed footer counts. -/
theorem File.counts (f : File l) :
    f.groups.map (·.rowCount) = f.metadata.rowGroups.map (·.numRows.toNat) ∧
      f.metadata.numRows = (f.denote.rows.length : Int) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Compatible.counts f

/-- One exact batch per original group, and the corresponding flattened ordered table. -/
theorem File.readAll_eos (f : File l) :
    readAll l f.schema f.bytes = .ok ⟨f.schema, ⟨f.groups, .eos⟩⟩ ∧
      (readAll l f.schema f.bytes).collect = .ok ⟨f.denote, .eos⟩ :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Compatible.events f

variable (f : File l)

/-- On independently witnessed bytes the additional check compares only the
original footer. It does not call the source event reader. -/
theorem File.check_footer :
    Layout.check l f.schema f.bytes = Layout.footerOK f.schema f.footer.start f.metadata.rowGroups :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Layout.Compatible.check_footer f

/-- The separate check decides layout of the complete independent page chains. -/
theorem File.layout_iff : Layout.check l f.schema f.bytes = true ↔ f.LocalLayout :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Layout.Compatible.layout_iff f

/-- Layout and ordered readback are distinct conclusions. -/
theorem File.layout_eos (ok : Layout.check l f.schema f.bytes = true) :
    f.LocalLayout ∧ readAll l f.schema f.bytes = .ok ⟨f.schema, ⟨f.groups, .eos⟩⟩ ∧
      (readAll l f.schema f.bytes).collect = .ok ⟨f.denote, .eos⟩ :=
  ⟨f.layout_iff.mp ok, f.readAll_eos⟩

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Compatible
