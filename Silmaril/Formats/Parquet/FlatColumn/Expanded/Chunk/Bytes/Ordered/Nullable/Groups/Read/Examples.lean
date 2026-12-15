module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Groups.Read.Thms
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Groups.Examples
public import Silmaril.Formats.Parquet.PageBody.Collection.Thms
import all Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Groups.Examples
import all Silmaril.Formats.Parquet.Snapshot.Defs
import all Silmaril.Formats.Parquet.Page.Header.Defs
import all Silmaril.Formats.ThriftCompact.Traversal.Defs

/-! Executable reads of all four chunks in the unchanged mixed two-group file. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32.GroupExamples

private theorem succeeds :
    ∀ (j : Fin snapshot.metadata.rowGroups.length) (i : Fin names.length),
      (readAt PageBody.payload OptionalChunkBytesExamples.limits {} (leaves.binding i) j.val).isSome := by
  decide +kernel

/-- The kernel checks success at all four positions. The ordered witness
determines the returned values, including the different null positions in y. -/
theorem reads (j : Fin snapshot.metadata.rowGroups.length) (i : Fin names.length) :
    readAt PageBody.payload OptionalChunkBytesExamples.limits {} (leaves.binding i) j.val =
      some ((expected[j.val]'(selected.groups.length_eq ▸ j.isLt)).map (· i)) := by
  obtain ⟨observed, run⟩ := Option.isSome_iff_exists.mp (succeeds j i)
  exact run.trans (congrArg some (selected.read_eq j i run))

end Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32.GroupExamples
