module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Bytes.Selected.Thms
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Bytes.Unique.Examples
import Silmaril.Formats.Parquet.FlatInt32Writer.Defs
import Silmaril.Formats.Parquet.Footer.Validation.ListNames.Thms
import all Batteries.Data.Except
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import all Silmaril.Formats.Parquet.Snapshot.Defs
import all Silmaril.Formats.Parquet.Footer.Metadata.Defs
import all Silmaril.Formats.Parquet.Footer.Validation.Defs
import all Silmaril.Formats.ThriftCompact.Traversal.Defs

/-! A separate codec-0 file wrapping the original 54-byte optional chunk.
The footer and both page headers select four slots, two of them null. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.OptionalChunk.SelectedExamples

open OptionalChunkBytesExamples (header headerBytes header_wire expected)
open Page.HeaderWire
open PageBody (table)

/-- One flat optional INT32 leaf, one group and one chunk at [4, 58). -/
@[expose] def footerBytes : List UInt8 :=
  [21, 4, 25, 44, 72, 6, 115, 99, 104, 101, 109, 97, 21, 2, 0,
   21, 2, 37, 2, 24, 1, 120, 0, 22, 8, 25, 28, 25, 28,
   38, 0, 28, 21, 2, 25, 37, 0, 6, 25, 24, 1, 120, 21, 0, 22, 8, 22, 108, 22, 108, 38, 8, 0, 0,
   22, 108, 22, 8, 0, 0]

@[expose] def source : Silmaril.Formats.Bytes := .ofList <|
  [0x50, 0x41, 0x52, 0x31] ++ OptionalChunkBytesExamples.sourceList ++
    footerBytes ++ [60, 0, 0, 0, 0x50, 0x41, 0x52, 0x31]

private def first : Page.Frame := ⟨header, ⟨4, 25⟩, ⟨25, 31⟩⟩
private def second : Page.Frame := ⟨header, ⟨31, 52⟩, ⟨52, 58⟩⟩

private theorem framed : ChunkFrames {} source ⟨4, 58⟩ [first, second] := by
  have a : sourceSlice source 4 25 = headerBytes := by decide +kernel
  have b : sourceSlice source 31 52 = headerBytes := by decide +kernel
  refine ⟨by decide, by decide +kernel, by decide, ?_⟩
  exact .cons ⟨⟨by decide, rfl, by decide, rfl, rfl, by decide⟩, a ▸ header_wire, by decide⟩ <|
    .cons ⟨⟨by decide, rfl, by decide, rfl, rfl, by decide⟩, b ▸ header_wire, by decide⟩ (.nil 58)

private theorem shifted {f g : Page.Frame} {slots : List (Option Int32)}
    (h : FramePage table 0 OptionalChunkBytesExamples.source f slots) (same : g.value = f.value)
    (body : (frameBody source g).toList = (frameBody OptionalChunkBytesExamples.source f).toList) :
    FramePage table 0 source g slots := by
  unfold FramePage
  rw [same, body]
  exact h

/-- Reuse both nullable page witnesses at their shifted offsets. -/
theorem chunkBytes : ChunkBytes table 0 {} source ⟨4, 58⟩ 4 expected := by
  obtain ⟨_, wire, _, _, _, pages, hp, order, count⟩ := OptionalChunkBytesExamples.chunkBytes
  rw [wire.unique OptionalChunkBytesExamples.chunkFrames] at hp
  refine ⟨_, framed, framed.1, framed.2.1, framed.2.2.2.toChain, pages, ?_, order, count⟩
  cases hp with
  | cons a rest =>
    cases rest with
    | cons b tail =>
      cases tail
      exact .cons (shifted a rfl (by decide +kernel)) (.cons (shifted b rfl (by decide +kernel)) .nil)

@[expose] def leaf : Footer.SchemaElement := ⟨some .int32, none, some .optional, "x", none⟩

@[expose] def column : Footer.ColumnChunk :=
  { fileOffset := 0
    metadata := {
      physicalType := .int32, encodings := [0, 3], pathInSchema := ["x"], codec := 0,
      numValues := 4, totalUncompressedSize := 54, totalCompressedSize := 54, dataPageOffset := 4,
      indexPageOffset := none, dictionaryPageOffset := none,
      bloomFilterOffset := none, bloomFilterLength := none }
    offsetIndexOffset := none, offsetIndexLength := none,
    columnIndexOffset := none, columnIndexLength := none }

@[expose] def group : Footer.RowGroup := ⟨[column], 54, 4, none, none⟩
@[expose] def metadata : Footer.Metadata :=
  ⟨2, [⟨none, none, none, "schema", some 1⟩, leaf], 4, [group], none⟩

theorem footer : Footer.readFooter {} source = .ok (⟨58, 118⟩, metadata) := by
  decide +kernel

private theorem valid : Footer.validate 58 32 metadata = .ok () := by
  unfold Footer.validate Footer.schemaLeaves
  rw [Footer.ListNames.schemaLeavesWith_eq]
  decide +kernel

def snapshot : Snapshot.Checked := ⟨source, ⟨58, 118⟩, metadata, #[group], false, false⟩

theorem checked : Snapshot.check (Failure := Unit) {} source = .ok snapshot := by
  rw [Snapshot.check, footer]
  simp only [Except.mapError, bind, Except.bind, valid]
  rfl

def binding : Binding snapshot ⟨"x", .int32, .optional⟩ := ⟨0, leaf, rfl, rfl, rfl, rfl⟩

theorem bound : bindColumn snapshot ⟨"x", .int32, .optional⟩ = .ok binding := by
  rfl

theorem rejects_required :
    bindColumn snapshot ⟨"x", .int32, .required⟩ = .error (.leafMismatch 0 ⟨"x", .int32, .required⟩) := by
  rfl

theorem selected : SelectedChunk .uncompressed {} binding group column ⟨4, 58⟩ expected where
  schema := ⟨_, rfl, rfl⟩
  groups := rfl
  groupAt := rfl
  columns := rfl
  path := rfl
  physical := rfl
  plain := by decide
  dictionary := rfl
  indexPage := rfl
  span := rfl
  nonnegative := by decide
  fileRows := rfl
  values := rfl
  pinned := rfl
  bytes := chunkBytes

/-- The snapshot and named leaf fix the codec and the complete nullable column. -/
theorem selected_iff (codec : RequiredChunk.ChunkCodec) (slots : List (Option Int32)) :
    (∃ b : Binding snapshot ⟨"x", .int32, .optional⟩, ∃ g c s, SelectedChunk codec {} b g c s slots) ↔
      codec = .uncompressed ∧ slots = expected := by
  refine ⟨fun ⟨_, _, _, _, h⟩ => h.unique selected, ?_⟩
  rintro ⟨rfl, rfl⟩
  exact ⟨binding, group, column, _, selected⟩

/-- The earlier null move preserves all three signed counts, the null
count and the ordered present values. No codec or binding can admit it. -/
theorem rejects_moved_null :
    let moved : List (Option Int32) := [none, some 5, none, some 9]
    (moved.length : Int) = metadata.numRows ∧ (moved.length : Int) = group.numRows ∧
    (moved.length : Int) = column.metadata.numValues ∧ moved.count none = expected.count none ∧
    moved.filterMap id = expected.filterMap id ∧
    ¬ ∃ codec, ∃ b : Binding snapshot ⟨"x", .int32, .optional⟩,
      ∃ g c s, SelectedChunk codec {} b g c s moved := by
  obtain ⟨len, nulls, vals, no⟩ := OptionalChunkBytesExamples.rejects_moved_null
  obtain ⟨_, _, file, rows, values⟩ := selected.agrees
  dsimp only
  rw [len]
  refine ⟨file, rows, values, nulls, vals, ?_⟩
  rintro ⟨codec, h⟩
  exact no ((OptionalChunkBytesExamples.slots_iff _).mpr ((selected_iff codec _).mp h).2)

end Silmaril.Formats.Parquet.FlatColumn.Expanded.OptionalChunk.SelectedExamples
