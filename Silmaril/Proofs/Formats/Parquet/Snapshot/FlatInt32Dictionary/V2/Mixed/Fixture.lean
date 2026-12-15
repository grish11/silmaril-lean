module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.ExampleBytes
import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Thms
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms
import Silmaril.Formats.ThriftCompact.Wire.Thms
import all Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fixture
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Footer

namespace Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Fixture

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Relational
open Snapshot.FlatInt32Dictionary Snapshot.FlatInt32Dictionary.V2.Mixed
open Snapshot.FlatInt32Dictionary.V2.Mixed.Examples
open Snapshot.FlatInt32Dictionary.V2.Examples (fields)
open DictionaryChunk.V2.Fallback (PlainBlock Data)
open Page.HeaderWire ThriftCompact.Wire

private def indexed : Chunk :=
  .dictionary ⟨4, 45⟩ (V2.Fixture.dictionary false) [.indexed (V2.Fixture.block false)]

-- Rebind the original required group's dictionary and ID page to this source.
private theorem indexedWire : indexed.Wire limits source 95 ⟨"x", .required⟩ 1 (V2.Examples.chunk false).metadata := by
  have old := V2.Fixture.col false
  have first := old.frames
  let d := V2.Fixture.dictionary false
  let b := V2.Fixture.block false
  have chain : DictionaryFrames limits.dictionary.page source ⟨4, 45⟩ d.frame [b.frame] := by
    refine ⟨by decide +kernel, first.count, first.within, ?_, first.headerBudget,
      .cons ⟨⟨by decide, rfl, by decide, rfl, rfl, by decide⟩, ?_, by decide⟩ (.nil _)⟩
    · rw [show sourceSlice source d.frame.header.start d.frame.header.stop = V2.Examples.dictionaryHeader
        by decide +kernel]
      exact V2.Fixture.leading false
    · rw [show sourceSlice source b.frame.header.start b.frame.header.stop = V2.Examples.dataHeader
        by decide +kernel]
      exact V2.Fixture.data false
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide, rfl, rfl, rfl, chain, old.header,
    ?_, by simp, by decide, old.entryLimit, old.byteLimit⟩, ?_, rfl, ?_⟩
  · change FlatColumn.Expanded.PlainInt32 (DictionaryChunk.body source d.frame).toList _
    rw [show (DictionaryChunk.body source d.frame).toList = (DictionaryChunk.body V2.Examples.source d.frame).toList
      by decide +kernel]
    exact old.words
  · intro p mem
    cases List.mem_singleton.mp mem
    have w := old.data b (.head _)
    exact ⟨w.header, by decide +kernel, w.mask, w.width, w.ids, w.lookup⟩
  · intro p mem
    cases List.mem_singleton.mp mem
    constructor <;> decide +kernel

private def header : Page.Header := ⟨4, 4, none, .dataV2 ⟨1, 0, 1, 0, 0, 0, true⟩⟩

private def a : PlainBlock :=
  ⟨⟨header, ⟨45, 66⟩, ⟨66, 70⟩⟩, true, .empty, [9, 0, 0, 0], [some 9]⟩

private def b : PlainBlock :=
  ⟨⟨header, ⟨70, 91⟩, ⟨91, 95⟩⟩, true, .empty, [253, 255, 255, 255], [some (-3)]⟩

private theorem plain : HeaderV2Wire {} plainHeader header := by
  let inner : List (Int × Value) :=
    [(1, .int .i32 1), (2, .int .i32 0), (3, .int .i32 1), (4, .int .i32 0),
      (5, .int .i32 0), (6, .int .i32 0)]
  refine ⟨[(1, .int .i32 3), (2, .int .i32 4), (3, .int .i32 4), (8, .struct inner)], ?_, ?_, ?_⟩
  · exact FieldsWire.i32 21 6 1 (by decide) <|
      FieldsWire.i32 21 8 1 (by decide) <|
      FieldsWire.i32 21 8 1 (by decide) <|
      FieldsWire.struct (rest := [0]) 92 5 (by decide)
        (FieldsWire.i32 21 2 1 (by decide) <|
          FieldsWire.i32 21 0 1 (by decide) <|
          FieldsWire.i32 21 2 1 (by decide) <|
          FieldsWire.i32 21 0 1 (by decide) <|
          FieldsWire.i32 21 0 1 (by decide) <|
          FieldsWire.i32 21 0 1 (by decide) (.stop 6)) (.stop 8)
  · simp [Fits, Value.Fits, FieldsFit, inner]
  · refine ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, inner, _, rfl, rfl, ?_⟩
    exact ⟨rfl, rfl, rfl, by decide, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩, by decide⟩

private theorem plainWire : PlainWire limits.plain source 95 ⟨"x", .required⟩ 2 chunk.metadata ⟨45, 95⟩ [a, b] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, rfl, rfl, by simp [chunk],
    by simp [chunk], ?_, ?_, rfl, by decide, ?_⟩
  · have ha : sourceSlice source 45 66 = plainHeader := by decide +kernel
    have hb : sourceSlice source 70 91 = plainHeader := by decide +kernel
    exact ⟨by decide, by decide +kernel, by decide,
      .cons ⟨⟨by decide, rfl, by decide, rfl, rfl, by decide⟩, ha ▸ plain, by decide⟩
        (.cons ⟨⟨by decide, rfl, by decide, rfl, rfl, by decide⟩, hb ▸ plain, by decide⟩ (.nil _))⟩
  · intro page mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    refine ⟨?_, ?_, ?_, ⟨[page.words], by simp, ?_⟩⟩
    · rcases mem with rfl | rfl <;> rfl
    · rcases mem with rfl | rfl <;> decide +kernel
    · rcases mem with rfl | rfl <;> exact ⟨rfl, rfl⟩
    · rcases mem with rfl | rfl <;> exact .cons (by unfold FlatColumn.Expanded.Int32Word; decide +kernel) .nil
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    constructor <;> refine ⟨?_, by decide⟩ <;> constructor <;> decide +kernel

private theorem ordered : List.Forall₂ (GroupWire limits source 95 fields) metadata.rowGroups parts := by
  have unique (i : Fin fields.length) : i = ⟨0, by decide⟩ := by
    apply Fin.ext
    have := i.isLt
    change i.val < 1 at this
    change i.val = 0
    omega
  refine .cons ?_ (.cons ?_ .nil)
  · intro i
    rw [unique i]
    exact ⟨_, indexed, rfl, indexedWire, rfl⟩
  · intro i
    rw [unique i]
    exact ⟨_, .plain ⟨45, 95⟩ [a, b], rfl, plainWire, rfl⟩

private theorem valid : Footer.FlatInt32Valid 95 32 metadata where
  version := .inr rfl
  depthFits := by decide
  schema := V2.Fixture.valid.schema
  rows := rfl
  groups := by
    intro g mem
    simp only [metadata, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    all_goals refine ⟨by decide, by decide, rfl, ?_⟩
    all_goals simp [Examples.group, chunk, V2.Examples.group, V2.Examples.chunk, V2.Examples.start,
      Footer.ColumnBounds, Footer.OptionalInterval, Footer.DataInterval]

private def file : File limits where
  bytes := source
  footer := ⟨95, 185⟩
  metadata := metadata
  framed := by constructor <;> decide +kernel
  wire := by rw [show Footer.footerLength source = 90 by decide +kernel]; exact fileWire
  valid := valid
  root := "s"
  fields := fields
  shape := rfl
  parts := parts
  ordered := ordered

private theorem fits : file.Fits := by
  refine ⟨by decide +kernel, by decide, by decide, by decide, by decide, ?_⟩
  simp [file, metadata, V2.Examples.group, Examples.group, fields, limits]

public theorem strict :
    (∃ f : File limits, f.bytes = source ∧ f.metadata = metadata ∧ f.Fits) ∧
    readAll limits (ToIpc.schema fields) source =
      .ok ⟨ToIpc.schema fields, ⟨parts.map AlignedColumns.ofRows, .eos⟩⟩ ∧
    (readAll limits (ToIpc.schema fields) source).collect = .ok ⟨⟨ToIpc.schema fields, parts.flatten⟩, .eos⟩ :=
  ⟨⟨file, rfl, rfl, fits⟩, file.readAll_eos fits⟩

public theorem wrong_mode :
    let bad := { chunk with metadata := { chunk.metadata with dictionaryPageOffset := some 45 } }
    Footer.ColumnBounds 95 bad ∧
      Internal.readColumn limits source 95 ⟨"x", .required⟩ 2 bad = .error (.dictionary .dictionaryOffset) :=
  ⟨by simp [chunk, Footer.ColumnBounds, Footer.DataInterval, Footer.OptionalInterval],
    spurious_dictionary plainWire rfl (by decide)⟩

end Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Fixture
