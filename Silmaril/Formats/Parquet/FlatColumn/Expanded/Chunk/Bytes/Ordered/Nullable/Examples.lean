module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Thms
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Pair.Examples
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Bytes.Examples
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Thms
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Thms
import Silmaril.Formats.Parquet.PageBody.Collection.Thms
import Silmaril.Formats.Parquet.Footer.Validation.ListNames.Thms
import Silmaril.Formats.Parquet.FlatInt32Writer.Defs
import all Batteries.Data.Except
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import all Silmaril.Formats.Parquet.Snapshot.Defs
import all Silmaril.Formats.Parquet.Footer.Metadata.Defs
import all Silmaril.Formats.Parquet.Footer.Validation.Defs
import all Silmaril.Formats.ThriftCompact.Traversal.Defs

/-! Two optional leaves share the same PLAIN suffix and differ only in their
definition levels. The required GZIP leaf is stored first but selected second. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32.Examples

open Page.HeaderWire
open PageBody (table)
open RequiredChunk
open OptionalChunkBytesExamples (header headerBytes header_wire)

/-- Schema and footer order is y, x, z. Physical order is x, y, z. -/
@[expose] def footerBytes : List UInt8 :=
  [21, 4, 25, 76, 72, 6, 115, 99, 104, 101, 109, 97, 21, 6, 0,
   21, 2, 37, 2, 24, 1, 121, 0, 21, 2, 37, 0, 24, 1, 120, 0, 21, 2, 37, 2, 24, 1, 122, 0,
   22, 4, 25, 28, 25, 60,
   38, 0, 28, 21, 2, 25, 37, 0, 6, 25, 24, 1, 121, 21, 0, 22, 4, 22, 54, 22, 54, 38, 104, 0, 0,
   38, 0, 28, 21, 2, 25, 37, 0, 6, 25, 24, 1, 120, 21, 4, 22, 4, 22, 60, 22, 96, 38, 8, 0, 0,
   38, 0, 28, 21, 2, 25, 37, 0, 6, 25, 24, 1, 122, 21, 0, 22, 4, 22, 54, 22, 54, 38, 158, 1, 0, 0,
   22, 168, 1, 22, 4, 0, 0]

@[expose] def source : Silmaril.Formats.Bytes := .ofList <|
  TwoColumnExamples.source.toList.take 52 ++ headerBytes ++ [3, 1, 5, 0, 0, 0] ++
    headerBytes ++ [3, 2, 5, 0, 0, 0] ++ footerBytes ++ [128, 0, 0, 0, 0x50, 0x41, 0x52, 0x31]

private theorem xBytes : RequiredChunk.ChunkBytes table 2 {} source ⟨4, 52⟩ 2 (TwoColumnExamples.xs.map some) :=
  TwoColumnExamples.xChunk.of_prefix_eq (by decide +kernel)

@[expose] def optionalFrame (start : Nat) : Page.Frame :=
  ⟨header, ⟨start, start + 21⟩, ⟨start + 21, start + 27⟩⟩

/-- The exact header bytes and extent determine the singleton frame chain. -/
theorem optionalFrames {source : Silmaril.Formats.Bytes} (start : Nat)
    (bound : start + 27 ≤ source.length) (hdr : sourceSlice source start (start + 21) = headerBytes) :
    ChunkFrames {} source ⟨start, start + 27⟩ [optionalFrame start] := by
  refine ⟨Nat.le_add_right _ _, bound, by change 1 ≤ ({} : Page.Limits).maxPages; decide, ?_⟩
  refine .cons ⟨⟨Nat.le_refl _, rfl, ?_, rfl, rfl, Nat.le_refl _⟩, ?_, ?_⟩ (.nil _)
  · change start < start + 21
    omega
  · change HeaderV2Wire {} (sourceSlice source start (start + 21)) header
    rw [hdr]
    exact header_wire
  · exact Nat.add_le_add_left (by decide : 21 ≤ 65536) start

/-- Bind the same one-page layout on any source with these exact header and body bytes. -/
theorem optionalBytes {source : Silmaril.Formats.Bytes} (start : Nat) (mask : UInt8) (slots : List (Option Int32))
    (bound : start + 27 ≤ source.length) (hdr : sourceSlice source start (start + 21) = headerBytes)
    (body : (frameBody source (optionalFrame start)).toList = [3, mask, 5, 0, 0, 0])
    (expanded : OptionalV2Int32 ⟨2, 1, 2, 0, 2⟩ [3, mask] [5, 0, 0, 0] slots) :
    OptionalChunk.ChunkBytes table 0 {} source ⟨start, start + 27⟩ 2 slots := by
  have wire := optionalFrames start bound hdr
  refine ⟨_, wire, wire.1, bound, wire.2.2.2.toChain, [slots], .cons ?_ .nil, by simp, (optional_counts expanded).1⟩
  refine ⟨⟨⟨6, 6⟩, ⟨2, 1, 2, 0, 2⟩, true⟩, rfl, [3, mask], [5, 0, 0, 0], ?_, expanded⟩
  rw [body]
  exact ⟨1, 2, 0, 2, some true, rfl, by decide, by decide, rfl, [5, 0, 0, 0], rfl, rfl, rfl,
    PageBody.table_admits_identity _⟩

private theorem yBytes : OptionalChunk.ChunkBytes table 0 {} source ⟨52, 79⟩ 2 [some 5, none] :=
  optionalBytes 52 1 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ((checkOptional_iff _ _ _ _).mp (by decide +kernel))

private theorem zBytes : OptionalChunk.ChunkBytes table 0 {} source ⟨79, 106⟩ 2 [none, some 5] :=
  optionalBytes 79 2 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ((checkOptional_iff _ _ _ _).mp (by decide +kernel))

@[expose] def leaf (name : String) : Footer.SchemaElement := ⟨some .int32, none, some .optional, name, none⟩

@[expose] def column (name : String) (offset : Int) : Footer.ColumnChunk :=
  { TwoColumnExamples.xColumn with
    metadata := { TwoColumnExamples.xColumn.metadata with
      pathInSchema := [name], codec := 0,
      totalCompressedSize := 27, totalUncompressedSize := 27, dataPageOffset := offset } }

@[expose] def group : Footer.RowGroup :=
  ⟨[column "y" 52, TwoColumnExamples.xColumn, column "z" 79], 84, 2, none, none⟩

@[expose] def metadata : Footer.Metadata :=
  ⟨2, [⟨none, none, none, "schema", some 3⟩, leaf "y", MixedGzipExamples.leaf, leaf "z"], 2, [group], none⟩

theorem footer : Footer.readFooter {} source = .ok (⟨106, 234⟩, metadata) := by
  decide +kernel

private theorem valid : Footer.validate 106 32 metadata = .ok () := by
  unfold Footer.validate Footer.schemaLeaves
  rw [Footer.ListNames.schemaLeavesWith_eq]
  decide +kernel

def snapshot : Snapshot.Checked := ⟨source, ⟨106, 234⟩, metadata, #[group], false, false⟩

theorem checked : Snapshot.check (Failure := Unit) {} source = .ok snapshot := by
  rw [Snapshot.check, footer]
  simp only [Except.mapError, bind, Except.bind, valid]
  rfl

@[expose] def names : List String := ["y", "x", "z"]

private def layout (i : Fin names.length) : Layout :=
  if i.val = 1 then .required else .optional

private def binding : (i : Fin 3) → Binding snapshot ⟨names[i.val]'i.isLt, .int32, layout i⟩
  | ⟨0, _⟩ => ⟨0, leaf "y", rfl, rfl, rfl, rfl⟩
  | ⟨1, _⟩ => ⟨1, MixedGzipExamples.leaf, rfl, rfl, rfl, rfl⟩
  | ⟨2, _⟩ => ⟨2, leaf "z", rfl, rfl, rfl, rfl⟩

def leaves : Leaves snapshot names where
  nonempty := by decide
  distinct := by decide
  schema := ⟨_, _, rfl, rfl, rfl⟩
  layout := layout
  binding := binding
  ordinal := by decide

theorem bound (i : Fin names.length) :
    bindColumn snapshot ⟨names[i.val], .int32, leaves.layout i⟩ = .ok (leaves.binding i) := by
  rcases i with ⟨_ | _ | _ | k, h⟩ <;> try rfl
  change k + 3 < 3 at h
  omega

@[expose] def row (y : Option Int32) (x : Int32) (z : Option Int32) : Row names.length :=
  fun i => if i.val = 0 then y else if i.val = 1 then some x else z

@[expose] def expected : List (Row names.length) := [row (some 5) 1 none, row none (-1) (some 5)]

def codecs (i : Fin names.length) : ChunkCodec :=
  if i.val = 1 then .gzip else .uncompressed

private def spans (i : Fin names.length) : Footer.Span :=
  if i.val = 0 then ⟨52, 79⟩ else if i.val = 1 then ⟨4, 52⟩ else ⟨79, 106⟩

theorem chunks : Chunks {} leaves group codecs (fun i => expected.map (· i)) := by
  refine ⟨rfl, rfl, by decide, rfl, rfl, spans, by decide, ?_⟩
  intro i
  rcases i with ⟨_ | _ | _ | k, h⟩
  · exact ⟨column "y" 52, rfl, rfl, yBytes, rfl, rfl, by decide, rfl, rfl, rfl, rfl⟩
  · exact ⟨TwoColumnExamples.xColumn, rfl, TwoColumnExamples.xs, rfl, rfl, xBytes, rfl, rfl, by decide,
      rfl, rfl, rfl, rfl⟩
  · exact ⟨column "z" 79, rfl, rfl, zBytes, rfl, rfl, by decide, rfl, rfl, rfl, rfl⟩
  · change k + 3 < 3 at h
    omega

theorem rows_iff (rows : List (Row names.length)) :
    Rows {} snapshot names rows ↔ rows = expected := by
  have ok : Rows {} snapshot names expected := ⟨leaves, group, codecs, chunks⟩
  exact ⟨fun h => h.unique ok, fun eq => eq ▸ ok⟩

@[expose] def exchanged : List (Row names.length) := [row none 1 (some 5), row (some 5) (-1) none]

/-- Both optional columns contain the same ordered present values. Exchanging
their null positions preserves all counts and the required column. -/
theorem rejects_exchanged :
    let project (rs : List (Row names.length)) (i : Fin 3) := rs.map (· i)
    project exchanged 0 = project expected 2 ∧ project exchanged 2 = project expected 0 ∧
    project exchanged 1 = project expected 1 ∧
    (project expected 0).filterMap id = (project expected 2).filterMap id ∧
    (∀ i, (project exchanged i).filterMap id = (project expected i).filterMap id ∧
      (project exchanged i).count none = (project expected i).count none) ∧
    (exchanged.length : Int) = metadata.numRows ∧ (exchanged.length : Int) = group.numRows ∧
    group.columns.map (·.metadata.numValues) = List.replicate 3 (exchanged.length : Int) ∧
    ¬ Rows {} snapshot names exchanged := by
  dsimp only
  rw [rows_iff]
  refine ⟨rfl, rfl, rfl, rfl, by decide, rfl, rfl, rfl, ?_⟩
  intro eq
  exact (by decide : [none, some 5] ≠ ([some 5, none] : List (Option Int32)))
    (congrArg (List.map (fun r : Row names.length => r ⟨0, by decide⟩)) eq)

end Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32.Examples
