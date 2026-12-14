module

public import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Column.Thms
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Bytes.Selected.Examples
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Examples
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms
import all Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Bytes.Selected.Examples
import all Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Examples
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import all Silmaril.Formats.Parquet.Snapshot.Defs
import all Silmaril.Formats.Parquet.Page.Header.Defs
import all Silmaril.Formats.ThriftCompact.Traversal.Defs

/-! Derive both column reads from the original chunk witnesses and explicit limits. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded

open Int32ByteArrayGroup (decodeInt32)
open Int32ByteArrayGroup.V2Plain (ColumnFits readColumnFor_complete)
open Plain.ByteArray.File (policy)

namespace OptionalChunk.SelectedExamples

private theorem optionalFits {rows chunk page : Nat} (r : 4 ≤ rows) (c : 54 ≤ chunk) (p : 6 ≤ page) :
    ColumnFits { maxRows := rows, maxChunkBytes := chunk, maxPageBytes := page } source group column ⟨4, 58⟩ := by
  have size : (54 : Int) ≤ chunk := by omega
  refine ⟨r, by simp [column], size, size, ?_⟩
  intro frames wire f mem
  rw [wire.unique framed] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;> exact ⟨rfl, p⟩

/-- The first page ends with a null and the next starts with a null. -/
theorem readOptionalColumn :
    readColumn binding {} policy (decodeInt32 {} .optional) 0 = .ok [some 5, none, none, some 9] :=
  readColumnFor_complete (limits := {}) selected.groupAt rfl selected.toCodecChunk
    (optionalFits (by decide) (by decide) (by decide))

/-- Both pages fit individually at three slots, but together they require four. -/
theorem optionalRowLimit :
    let caps (n : Nat) : FlatColumn.Limits := { maxRows := n, maxChunkBytes := 54, maxPageBytes := 6 }
    let read := fun n =>
      readColumnFor .uncompressed binding (caps n) policy (decodeInt32 { column := caps n } .optional) 0
    read 4 = .ok [some 5, none, none, some 9] ∧ read 3 = .error (.column 0 0 "x" (.rowLimit 3 4)) := by
  intro caps read
  exact ⟨readColumnFor_complete (limits := { column := caps 4 }) selected.groupAt rfl selected.toCodecChunk
    (optionalFits (by decide) (by decide) (by decide)), by decide +kernel⟩

end OptionalChunk.SelectedExamples

namespace RequiredChunk.MixedCodecExamples

/-- The second column is required, with codec 0 and a negative PLAIN value. -/
theorem readRequiredColumn :
    readColumn (leaves.binding ⟨1, by decide⟩) {} policy (decodeInt32 {} .required) 0 =
      .ok [some 2, some (-2)] := by
  obtain ⟨_, _, _, cols⟩ := chunks
  obtain ⟨c, pos, k⟩ := cols ⟨1, by decide⟩
  have atY : group.columns[1]? = some yColumn := rfl
  cases Option.some.inj (pos.symm.trans atY)
  have span : Page.columnSpan snapshot.footer.start yColumn.metadata = some ⟨52, 84⟩ := rfl
  rw [Option.some.inj (k.1.symm.trans span)] at k
  apply readColumnFor_complete (limits := {}) (binding := leaves.binding ⟨1, by decide⟩) (group := group)
    rfl atY ⟨_, rfl, k⟩
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro frames wire f mem
  have parsed : Page.readChunk {} source ⟨52, 84⟩ = .ok [MixedGzipExamples.second] := by decide +kernel
  rw [Except.ok.inj ((Page.HeaderWire.readChunk_wire wire).symm.trans parsed)] at mem
  cases List.mem_singleton.mp mem
  exact ⟨rfl, by decide⟩

end RequiredChunk.MixedCodecExamples

end Silmaril.Formats.Parquet.FlatColumn.Expanded
