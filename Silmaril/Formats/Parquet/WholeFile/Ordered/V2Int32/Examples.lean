module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int32.Thms
public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Readback.Projection.Examples
import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Examples
import Silmaril.Formats.Parquet.Snapshot.Footer.Examples
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Groups.Thms
import all Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Projection.Examples

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int32.Examples

open Silmaril.Relational FlatColumn.Expanded.OrderedInt32.Examples

/-- All three original columns have independent witnesses, including GZIP x. -/
def original : File {} {} where
  snapshot := snapshot
  framed := by constructor <;> decide +kernel
  wire := by
    change Footer.Wire.Int32MetadataWire footerReader 0 (Footer.footerLength source) metadata
    rw [show Footer.footerLength source = 128 by decide +kernel]
    exact fileMetadataWire
  validated := { footerValid with depthFits := by decide }
  names := names
  leaves := leaves
  parts := [expected]
  ordered := by
    refine ⟨⟨?_, ?_, ?_⟩, .cons ⟨codecs, chunks.groupChunks⟩ .nil, rfl⟩
    · intro j
      have first : j = ⟨0, by decide⟩ := Subsingleton.elim (α := Fin 1) _ _
      subst j
      exact chunks.groupAt
    · simp [chunks.groups, chunks.fileRows, chunks.nonnegative]
    · rw [chunks.groups]; simp

theorem original_iff (table : Scan.Observation String Value) :
    valid {} {} source table ↔ table = original.denote :=
  original.valid_iff table

/-- The known 448-byte z,y stream reads back as a projection of the full table. -/
theorem zy_table :
    let q : Scan.Projection original.schema :=
      ⟨2, fun i => if i.val = 0 then ⟨2, by decide⟩ else ⟨0, by decide⟩⟩
    FlatProjection.Events.ToIpc.convert {} {} source #[2, 0] = .ok zyWire ∧
      Arrow.MixedFlat.Timestamp.read {} zyWire = .ok (original.projectedStream q) := by
  obtain ⟨written, read, _⟩ := zyIpc_of_limits (output := {}) (by constructor <;> decide)
  exact ⟨written, read⟩

private def pick (i : Fin 3) : Fin 2 := if i.val = 1 then 1 else 0
private def zyz : Scan.Projection original.schema := ⟨3, index ∘ pick⟩

private theorem raw : original.Uncompressed zyz := by
  intro i j c pos
  have h : ∀ (i : Fin 3) (j : Fin 1),
      (metadata.rowGroups[j.val].columns[(zyz.index i).val]?).map (·.metadata.codec) = some 0 := by decide +kernel
  have pin := h i j
  erw [pos] at pin
  exact Option.some.inj pin

/-- Repetition copies nulls at the original positions. The request visits
z twice, y once and never x. -/
theorem zyz_table :
    ∃ bytes, FlatProjection.Events.ToIpc.convert {} {} source #[2, 0, 2] = .ok bytes ∧
      Arrow.MixedFlat.Timestamp.read {} bytes =
        .ok ⟨[⟨"z", true, .int32⟩, ⟨"y", true, .int32⟩, ⟨"z", true, .int32⟩],
          [⟨2, [.int32 [none, some 5], .int32 [some 5, none], .int32 [none, some 5]]⟩]⟩ := by
  let p := original.projection zyz raw
  have request : FlatProjection.Events.OpenFits {} (original.selection zyz) #[2, 0, 2] := by
    refine ⟨?_, ?_, ?_, ?_, rfl, ?_⟩ <;> decide +kernel
  have groups (j : Fin original.snapshot.metadata.rowGroups.length) : p.GroupFits {} j :=
    fun i => zyFits j (pick i)
  have caps : p.PrefixFits {} := by constructor <;> decide +kernel
  have fits (j : Fin original.snapshot.metadata.rowGroups.length) : p.RecordFits j {} := by
    have first : j = ⟨0, by decide⟩ := Subsingleton.elim (α := Fin 1) _ _
    subst j
    constructor <;> decide +kernel
  obtain ⟨written, read⟩ := original.convert_project (src := {}) zyz raw request (by decide) groups caps fits
  exact ⟨_, written, read⟩

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int32.Examples
