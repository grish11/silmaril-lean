module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Groups.Thms
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Examples
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Examples
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Thms
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Thms
import Silmaril.Formats.Parquet.Footer.Validation.ListNames.Thms
import Silmaril.Formats.Parquet.Footer.Validation.Thms
import Silmaril.Formats.Parquet.Snapshot.Thms
import Silmaril.Formats.Parquet.FlatInt32Writer.Defs
import all Batteries.Data.Except
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import all Silmaril.Formats.Parquet.Snapshot.Defs
import all Silmaril.Formats.Parquet.Footer.Metadata.Defs
import all Silmaril.Formats.Parquet.Footer.Validation.Defs
import all Silmaril.Formats.ThriftCompact.Traversal.Defs

/-! Two equal-length groups with required x and optional y. The data
are stored by column. Only the footer and trailer are new. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32.GroupExamples

open RequiredChunk
open PageBody (table)

/-- Group 0 declares GZIP for x. The other chunks declare UNCOMPRESSED. -/
@[expose] def footerBytes : List UInt8 :=
  [21, 4, 25, 60, 72, 6, 115, 99, 104, 101, 109, 97, 21, 4, 0,
   21, 2, 37, 0, 24, 1, 120, 0, 21, 2, 37, 2, 24, 1, 121, 0, 22, 8, 25, 44,
   25, 44,
   38, 0, 28, 21, 2, 25, 37, 0, 6, 25, 24, 1, 120, 21, 4, 22, 4, 22, 60, 22, 96, 38, 8, 0, 0,
   38, 0, 28, 21, 2, 25, 37, 0, 6, 25, 24, 1, 121, 21, 0, 22, 4, 22, 54, 22, 54, 38, 168, 1, 0, 0,
   22, 114, 22, 4, 0, 25, 44,
   38, 0, 28, 21, 2, 25, 37, 0, 6, 25, 24, 1, 120, 21, 0, 22, 4, 22, 64, 22, 64, 38, 104, 0, 0,
   38, 0, 28, 21, 2, 25, 37, 0, 6, 25, 24, 1, 121, 21, 0, 22, 4, 22, 54, 22, 54, 38, 222, 1, 0, 0,
   22, 118, 22, 4, 0, 0]

@[expose] def source : Silmaril.Formats.Bytes := .ofList <|
  TwoColumnExamples.source.toList.take 84 ++ Page.HeaderWire.sourceSlice Examples.source 52 106 ++
    footerBytes ++ [152, 0, 0, 0, 0x50, 0x41, 0x52, 0x31]

private theorem x₀ : ChunkBytes table 2 {} source ⟨4, 52⟩ 2 (TwoColumnExamples.xs.map some) :=
  TwoColumnExamples.xChunk.of_prefix_eq (by decide +kernel)

private theorem x₁ : ChunkBytes table 0 {} source ⟨52, 84⟩ 2 (TwoColumnExamples.ys.map some) :=
  (MixedCodecExamples.yBytes 0).of_prefix_eq (by decide +kernel)

private theorem y₀ : OptionalChunk.ChunkBytes table 0 {} source ⟨84, 111⟩ 2 [some 5, none] :=
  Examples.optionalBytes 84 1 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ((checkOptional_iff _ _ _ _).mp (by decide +kernel))

private theorem y₁ : OptionalChunk.ChunkBytes table 0 {} source ⟨111, 138⟩ 2 [none, some 5] :=
  Examples.optionalBytes 111 2 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ((checkOptional_iff _ _ _ _).mp (by decide +kernel))

@[expose] def rawX : Footer.ColumnChunk :=
  { TwoColumnExamples.yColumn with
    metadata := { TwoColumnExamples.yColumn.metadata with pathInSchema := ["x"], codec := 0 } }

@[expose] def first : Footer.RowGroup := ⟨[TwoColumnExamples.xColumn, Examples.column "y" 84], 57, 2, none, none⟩
@[expose] def second : Footer.RowGroup := ⟨[rawX, Examples.column "y" 111], 59, 2, none, none⟩
@[expose] def metadata : Footer.Metadata :=
  ⟨2, [⟨none, none, none, "schema", some 2⟩, MixedGzipExamples.leaf, Examples.leaf "y"],
    4, [first, second], none⟩

theorem footer : Footer.readFooter {} source = .ok (⟨138, 290⟩, metadata) := by
  decide +kernel

private theorem valid : Footer.validate 138 32 metadata = .ok () := by
  unfold Footer.validate Footer.schemaLeaves
  rw [Footer.ListNames.schemaLeavesWith_eq]
  decide +kernel

def snapshot : Snapshot.Checked := ⟨source, ⟨138, 290⟩, metadata, #[first, second], false, false⟩

theorem checked : Snapshot.check (Failure := Unit) {} source = .ok snapshot := by
  rw [Snapshot.check, footer]
  simp only [Except.mapError, bind, Except.bind, valid]
  rfl

theorem order : GroupOrder snapshot where
  indexed j := by rw [(Snapshot.check_groups checked).2, List.getElem?_eq_getElem j.isLt]
  declared := Footer.validate_signed_rowCounts valid
  separate := by decide

@[expose] def names : List String := ["x", "y"]

private def layout (i : Fin names.length) : Layout :=
  if i.val = 0 then .required else .optional

private def binding : (i : Fin 2) → Binding snapshot ⟨names[i.val]'i.isLt, .int32, layout i⟩
  | ⟨0, _⟩ => ⟨0, MixedGzipExamples.leaf, rfl, rfl, rfl, rfl⟩
  | ⟨1, _⟩ => ⟨1, Examples.leaf "y", rfl, rfl, rfl, rfl⟩

def leaves : Leaves snapshot names where
  nonempty := by decide
  distinct := by decide
  schema := ⟨_, _, rfl, rfl, rfl⟩
  layout := layout
  binding := binding
  ordinal := by decide

theorem bound (i : Fin names.length) :
    bindColumn snapshot ⟨names[i.val], .int32, leaves.layout i⟩ = .ok (leaves.binding i) := by
  rcases i with ⟨_ | _ | k, h⟩ <;> try rfl
  change k + 2 < 2 at h
  omega

@[expose] def row (x : Int32) (y : Option Int32) : Row names.length :=
  fun i => if i.val = 0 then some x else y

@[expose] def expected : List (List (Row names.length)) :=
  [[row 1 (some 5), row (-1) none], [row 2 none, row (-2) (some 5)]]

private def spans (x y : Footer.Span) (i : Fin names.length) := if i.val = 0 then x else y

private theorem firstRows : GroupRows {} leaves first [row 1 (some 5), row (-1) none] := by
  refine ⟨(fun i => if i.val = 0 then .gzip else .uncompressed), rfl,
    spans ⟨4, 52⟩ ⟨84, 111⟩, by decide, ?_⟩
  intro i
  rcases i with ⟨_ | _ | k, h⟩
  · exact ⟨TwoColumnExamples.xColumn, rfl, TwoColumnExamples.xs, rfl, rfl, x₀, rfl, rfl, by decide,
      rfl, rfl, rfl, rfl⟩
  · exact ⟨Examples.column "y" 84, rfl, rfl, y₀, rfl, rfl, by decide, rfl, rfl, rfl, rfl⟩
  · change k + 2 < 2 at h
    omega

private theorem secondRows : GroupRows {} leaves second [row 2 none, row (-2) (some 5)] := by
  refine ⟨(fun _ => .uncompressed), rfl, spans ⟨52, 84⟩ ⟨111, 138⟩, by decide, ?_⟩
  intro i
  rcases i with ⟨_ | _ | k, h⟩
  · exact ⟨rawX, rfl, TwoColumnExamples.ys, rfl, rfl, x₁, rfl, rfl, by decide, rfl, rfl, rfl, rfl⟩
  · exact ⟨Examples.column "y" 111, rfl, rfl, y₁, rfl, rfl, by decide, rfl, rfl, rfl, rfl⟩
  · change k + 2 < 2 at h
    omega

theorem selected : Ordered {} leaves expected expected.flatten :=
  ⟨order, .cons firstRows (.cons secondRows .nil), rfl⟩

theorem rows_iff (ps : List (List (Row names.length))) (rs : List (Row names.length)) :
    (∃ ls : Leaves snapshot names, Ordered {} ls ps rs) ↔ ps = expected ∧ rs = expected.flatten := by
  refine ⟨fun ⟨_, k⟩ => k.unique selected, ?_⟩
  rintro ⟨rfl, rfl⟩
  exact ⟨leaves, selected⟩

@[expose] def exchanged : List (List (Row names.length)) :=
  [[row 1 none, row (-1) (some 5)], [row 2 (some 5), row (-2) none]]

/-- Exchange only y across the fixed footer ordinals. Both groups retain
their counts and present values. No alternative partition admits these rows. -/
theorem rejects_exchanged :
    let project (ps : List (List (Row names.length))) (i : Fin 2) := ps.map (fun rs => rs.map (· i))
    project exchanged 0 = project expected 0 ∧ project exchanged 1 = (project expected 1).reverse ∧
    (project expected 1).map (·.filterMap id) = [[5], [5]] ∧
    (project exchanged 1).map (·.filterMap id) = [[5], [5]] ∧
    (project exchanged 1).map (·.count none) = (project expected 1).map (·.count none) ∧
    exchanged.map (fun rs => (rs.length : Int)) = metadata.rowGroups.map (·.numRows) ∧
    (exchanged.flatten.length : Int) = metadata.numRows ∧
    ¬ ∃ ls : Leaves snapshot names, ∃ ps, Ordered {} ls ps exchanged.flatten := by
  refine ⟨rfl, rfl, rfl, rfl, by decide, rfl, rfl, ?_⟩
  rintro ⟨_, _, k⟩
  exact (by decide : [none, some 5, some 5, none] ≠ ([some 5, none, none, some 5] : List (Option Int32)))
    (congrArg (List.map (fun r : Row names.length => r ⟨1, by decide⟩)) (k.unique selected).2)

end Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32.GroupExamples
