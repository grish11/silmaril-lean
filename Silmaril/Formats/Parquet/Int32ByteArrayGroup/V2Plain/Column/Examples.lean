module

public import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Column.Thms
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Bytes.Selected.Examples
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Examples
import all Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Bytes.Selected.Examples
import all Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Examples
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import all Silmaril.Formats.Parquet.Int32ByteArrayGroup.Defs
import all Silmaril.Formats.Parquet.FlatScan.Scalar.Defs
import all Silmaril.Formats.Parquet.Snapshot.Defs
import all Silmaril.Formats.Parquet.Page.Header.Defs
import all Silmaril.Formats.ThriftCompact.Traversal.Defs

/-! Kernel-check reader success on two existing files. The independent
chunk witnesses supply the returned slots. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded

open Int32ByteArrayGroup (decodeInt32)
open Int32ByteArrayGroup.V2Plain (readColumn_eq)
open Plain.ByteArray.File (policy)

private theorem read_of_success {snapshot : Snapshot.Checked} {name : String} {layout : Layout}
    {b : Binding snapshot ⟨name, .int32, layout⟩} {g : Footer.RowGroup} {c : Footer.ColumnChunk}
    {s : Footer.Span} {slots : List (Option Int32)}
    (group : snapshot.groupAt 0 = some g) (pos : g.columns[b.columnOrdinal]? = some c)
    (witness : OrderedInt32.Column {} g c s .uncompressed slots layout b)
    (success : (readColumn b {} policy (decodeInt32 {} layout) 0).toOption.isSome) :
    readColumn b {} policy (decodeInt32 {} layout) 0 = .ok slots := by
  cases read : readColumn .. with
  | error _ => simp [read, Except.toOption] at success
  | ok _ => exact congrArg Except.ok (readColumn_eq (limits := {}) group pos witness read)

namespace OptionalChunk.SelectedExamples

/-- The first page ends with a null and the next starts with a null. -/
theorem readOptionalColumn :
    readColumn binding {} policy (decodeInt32 {} .optional) 0 = .ok [some 5, none, none, some 9] :=
  read_of_success selected.groupAt rfl selected.toCodecChunk (by decide +kernel)

end OptionalChunk.SelectedExamples

namespace RequiredChunk.MixedCodecExamples

/-- The second column is required, with codec 0 and a negative PLAIN value. -/
theorem readRequiredColumn :
    readColumn (leaves.binding ⟨1, by decide⟩) {} policy (decodeInt32 {} .required) 0 =
      .ok [some 2, some (-2)] := by
  obtain ⟨_, _, _, cols⟩ := chunks
  obtain ⟨c, pos, k⟩ := cols ⟨1, by decide⟩
  exact read_of_success (g := group) rfl pos ⟨_, rfl, k⟩ (by decide +kernel)

end RequiredChunk.MixedCodecExamples

end Silmaril.Formats.Parquet.FlatColumn.Expanded
