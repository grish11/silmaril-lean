module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Thms
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Gzip.Pair.Examples
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Thms
import Silmaril.Formats.Parquet.Footer.Validation.Thms
import Silmaril.Formats.Parquet.Footer.Validation.ListNames.Thms
import Silmaril.Formats.Parquet.FlatInt32Writer.Defs
import all Batteries.Data.Except
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import all Silmaril.Formats.Parquet.Snapshot.Defs
import all Silmaril.Formats.Parquet.Footer.Metadata.Defs
import all Silmaril.Formats.Parquet.Footer.Validation.Defs
import all Silmaril.Formats.ThriftCompact.Traversal.Defs

/-! A separate mixed-codec file. Only the declared codec of the raw
second chunk differs from the two-column GZIP regression. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk.MixedCodecExamples

open Page.HeaderWire
open PageBody (table)
open TwoColumnExamples (xs ys xColumn yLeaf)

/-- Offset 160 holds the Compact zigzag integer for y's codec. Replace
the encoded GZIP ID (4) with UNCOMPRESSED (0) in a copy. -/
@[expose] def source : Silmaril.Formats.Bytes :=
  .ofList (TwoColumnExamples.source.toList.set 160 0)

private theorem xChunk : ChunkBytes table 2 {} source ⟨4, 52⟩ 2 (xs.map some) :=
  TwoColumnExamples.xChunk.of_prefix_eq (by decide +kernel)

theorem raw : UncompressedPages {} source ⟨52, 84⟩ := by
  have hdr : sourceSlice source 52 76 = Page.HeaderWire.Examples.headerBytes := by decide +kernel
  refine ⟨[MixedGzipExamples.second], ?_, ?_⟩
  · exact ⟨by decide, by decide +kernel, by decide,
      .cons ⟨⟨by decide, rfl, by decide, rfl, rfl, by decide⟩,
        hdr ▸ Page.HeaderWire.Examples.header_wire, by decide⟩ (.nil 84)⟩
  · intro f hf
    cases List.mem_singleton.mp hf
    rfl

/-- Raw byte evidence can use any codec ID because the page uses identity. -/
theorem yBytes (codec : Int) : ChunkBytes table codec {} source ⟨52, 84⟩ 2 (ys.map some) := by
  have h : ChunkBytes table 2 {} source ⟨52, 84⟩ 2 (ys.map some) :=
    TwoColumnExamples.yChunk.of_prefix_eq (by decide +kernel)
  exact h.change_codec_of_raw raw

@[expose] def yColumn : Footer.ColumnChunk :=
  { TwoColumnExamples.yColumn with metadata := { TwoColumnExamples.yColumn.metadata with codec := 0 } }

@[expose] def group : Footer.RowGroup := { TwoColumnExamples.group with columns := [xColumn, yColumn] }

@[expose] def metadata : Footer.Metadata := { TwoColumnExamples.metadata with rowGroups := [group] }

theorem footer : Footer.readFooter {} source = .ok (⟨84, 177⟩, metadata) := by
  decide +kernel

private theorem valid : Footer.validate 84 32 metadata = .ok () := by
  unfold Footer.validate Footer.schemaLeaves
  rw [Footer.ListNames.schemaLeavesWith_eq]
  decide +kernel

def snapshot : Snapshot.Checked := ⟨source, ⟨84, 177⟩, metadata, #[group], false, false⟩

theorem checked : Snapshot.check (Failure := Unit) {} source = .ok snapshot := by
  rw [Snapshot.check, footer]
  simp only [Except.mapError, bind, Except.bind, valid]
  rfl

@[expose] def names : List String := ["x", "y"]

private def binding : (i : Fin 2) → Binding snapshot ⟨names[i.val]'i.isLt, .int32, .required⟩
  | ⟨0, _⟩ => ⟨0, MixedGzipExamples.leaf, rfl, rfl, rfl, rfl⟩
  | ⟨1, _⟩ => ⟨1, yLeaf, rfl, rfl, rfl, rfl⟩

def leaves : RequiredLeaves snapshot names where
  nonempty := by decide
  distinct := by decide
  schema := ⟨_, _, rfl, rfl, rfl⟩
  binding := binding
  ordinal := by decide

theorem bound (i : Fin names.length) :
    bindColumn snapshot ⟨names[i.val], .int32, .required⟩ = .ok (leaves.binding i) := by
  rcases i with ⟨_ | _ | k, h⟩ <;> try rfl
  change k + 2 < 2 at h
  omega

@[expose] def codecs : ChunkCodecs names.length :=
  fun _ i => if i.val = 0 then .gzip else .uncompressed

@[expose] def expected : List (Fin names.length → Int32) :=
  TwoColumnExamples.expected.map fun p i => if i.val = 0 then p.1 else p.2

private def spans (i : Fin names.length) : Footer.Span :=
  if i.val = 0 then ⟨4, 52⟩ else ⟨52, 84⟩

theorem chunks : CodecChunks codecs {} leaves group (fun i => expected.map (· i)) := by
  refine ⟨rfl, spans, by decide, ?_⟩
  intro i
  rcases i with ⟨_ | _ | k, h⟩
  · exact ⟨xColumn, rfl, rfl, xChunk, rfl, rfl, by decide, rfl, rfl, rfl, rfl⟩
  · exact ⟨yColumn, rfl, rfl, yBytes 0, rfl, rfl, by decide, rfl, rfl, rfl, rfl⟩
  · change k + 2 < 2 at h
    omega

theorem selected : CodecOrdered codecs {} leaves [expected] expected where
  declared := Footer.validate_signed_rowCounts valid
  groups := .cons (CodecOrderedGroup.iff_projections.mpr chunks) .nil
  ordered := rfl

theorem rows_iff (rows : List (Fin names.length → Int32)) :
    (∃ b : RequiredLeaves snapshot names, ∃ cs parts, CodecOrdered cs {} b parts rows) ↔ rows = expected := by
  refine ⟨fun ⟨_, _, _, h⟩ => (h.unique selected).2, ?_⟩
  rintro rfl
  exact ⟨leaves, codecs, _, selected⟩

/-- Any other assignment to y, including GZIP, contradicts the footer,
even allowing arbitrary values, boundaries, bindings and x codec. -/
theorem rejects_wrong_y (cs : ChunkCodecs names.length) (wrong : cs group ⟨1, by decide⟩ ≠ .uncompressed) :
    ¬ ∃ b : RequiredLeaves snapshot names, ∃ parts rows, CodecOrdered cs {} b parts rows := by
  rintro ⟨_, _, _, h⟩
  exact wrong (h.codec_eq selected ⟨0, by decide⟩ ⟨1, by decide⟩)

end Silmaril.Formats.Parquet.FlatColumn.Expanded.RequiredChunk.MixedCodecExamples
