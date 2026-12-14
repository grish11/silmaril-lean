module

public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Projection.Thms
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Examples
public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.Defs
import all Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Examples
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import all Silmaril.Formats.Parquet.FlatProjection.Defs
import all Silmaril.Formats.Parquet.Int32ByteArrayGroup.Defs
import all Silmaril.Formats.Parquet.FlatScan.Scalar.Defs
import all Silmaril.Formats.Parquet.Snapshot.Defs
import all Silmaril.Formats.Parquet.Page.Header.Defs
import all Silmaril.Formats.ThriftCompact.Traversal.Defs

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32.Examples

open FlatProjection.Events (Int32Projection)

def zy : FlatProjection.Events.Checked :=
  ⟨snapshot, 2, Fin.cases (.int32 "z" .optional (leaves.binding ⟨2, by decide⟩))
    (Fin.cases (.int32 "y" .optional (leaves.binding ⟨0, by decide⟩)) Fin.elim0)⟩

private theorem opened : FlatProjection.Events.openFile {} source #[2, 0] = .ok zy := by
  have fits : ¬ ({} : FlatProjection.Events.Limits).primitive.column.maxFileBytes < source.length :=
    by decide +kernel
  unfold FlatProjection.Events.openFile
  dsimp only
  rw [ite_eq_right fits, checked]
  rfl

private def index (i : Fin zy.width) : Fin names.length :=
  if i.val = 0 then ⟨2, by decide⟩ else ⟨0, by decide⟩

/-- Restrict the original three-leaf byte witnesses to the two requested ordinals. -/
def zyProjection : Int32Projection zy {} where
  name i := names[(index i).val]
  layout i := leaves.layout (index i)
  binding i := leaves.binding (index i)
  selected i := by
    rcases i with ⟨_ | _ | k, h⟩ <;> try rfl
    change k + 2 < 2 at h
    omega
  slots i _ := expected.map (· (index i))
  witness i j := by
    have first : j = ⟨0, by decide⟩ := Subsingleton.elim (α := Fin 1) _ _
    subst j
    obtain ⟨spans, _, cols⟩ := chunks.columns
    obtain ⟨c, pos, col⟩ := cols (index i)
    have raw : codecs (index i) = .uncompressed := by
      unfold index
      split <;> rfl
    rw [raw] at col
    exact ⟨c, spans (index i), by rw [leaves.ordinal]; exact pos, col⟩

/-- GZIP x is not selected. Both optional columns contain only 5 when
present, so these ordered rows distinguish the two null masks. -/
theorem zyEquivalent :
    FlatProjection.Events.ToIpc.fields zyProjection.schema = [⟨"z", true, .int32⟩, ⟨"y", true, .int32⟩] ∧
      zyProjection.trace.rows.map (fun r => (r ⟨0, by decide⟩, r ⟨1, by decide⟩)) =
        [(none, some 5), (some 5, none)] ∧
      Arrow.Events.EventStream.Equivalent (FlatProjection.Events.readAll {} source #[2, 0])
        (.ok ⟨zyProjection.schema, zyProjection.trace⟩) := by
  have eos : (zy.trace {}).termination = .eos := by decide +kernel
  exact ⟨rfl, rfl, FlatProjection.Events.readAll_int32_equivalent opened (by decide) zyProjection eos⟩

end Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32.Examples
