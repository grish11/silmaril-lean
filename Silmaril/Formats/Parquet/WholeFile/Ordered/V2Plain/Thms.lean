module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Defs
public import Silmaril.Formats.Parquet.Snapshot.Footer.Wire.Thms
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.File

variable {limits : Int32ByteArrayGroup.Limits} (file : File limits)

/-- Every chunk has the name and physical type of its own schema position
and satisfies the strict interval bounds. -/
theorem associated {g : Footer.RowGroup} (mem : g ∈ file.metadata.rowGroups)
    (i : Fin file.schema.width) {c : Footer.ColumnChunk} (at_ : g.columns[i.val]? = some c) :
    c.metadata.pathInSchema = [(file.schema.kind i).1] ∧
      c.metadata.physicalType = (file.schema.kind i).2.physical ∧ Footer.ColumnBounds file.footer.start c :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.associated file mem i at_

/-- Derive the existing ordered file judgment at the original limits.
The snapshot and all page callbacks are proved from independent bytes. -/
theorem derivation : Nonempty (Ordered.Derivation limits file.bytes file.denote) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.derivation file

theorem valid : Ordered.valid file.bytes file.denote := ⟨limits, file.derivation⟩

/-- Transposition and group concatenation preserve every typed slot.
In particular nulls and present empty bytes remain distinct. -/
theorem project (i : Fin file.schema.width) :
    file.denote.rows.map (· i) = (file.groups.map fun g => g.values i).flatten :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.project file i

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.File
