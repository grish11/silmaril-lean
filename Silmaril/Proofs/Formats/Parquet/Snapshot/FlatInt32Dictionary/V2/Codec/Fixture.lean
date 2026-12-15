module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.ExampleBytes
import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.Thms
import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Layout.Thms
import Silmaril.Formats.Parquet.DictionaryChunk.V2.Snappy.Examples
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.Footer
import Silmaril.Formats.ThriftCompact.Wire.Thms

namespace Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.Fixture

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Relational
open Snapshot.FlatInt32Dictionary.ToIpc (schema)
open Snapshot.FlatInt32Dictionary.V2.Codec Snapshot.FlatInt32Dictionary.V2.Codec.Examples
open DictionaryChunk.V2.Fallback (PlainBlock)
open DictionaryChunk.V2.Fallback.Examples (plainHeader)
open Page.HeaderWire ThriftCompact.Wire

private def b : PlainBlock :=
  ⟨⟨⟨14, 14, none, .dataV2 ⟨4, 1, 4, 0, 2, 0, false⟩⟩, ⟨95, 119⟩, ⟨119, 133⟩⟩,
    false, .ofList [3, 11], [24, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0],
    [some 24, some 9, none, some 0]⟩

private theorem header : HeaderV2Wire {} plainHeader b.frame.value := by
  let inner : List (Int × Value) :=
    [(1, .int .i32 4), (2, .int .i32 1), (3, .int .i32 4), (4, .int .i32 0),
      (5, .int .i32 2), (6, .int .i32 0), (7, .bool false), (8, .struct [])]
  refine ⟨[(1, .int .i32 3), (2, .int .i32 14), (3, .int .i32 14), (8, .struct inner)], ?_, ?_, ?_⟩
  · exact FieldsWire.i32 0x15 6 1 (by decide) <|
      FieldsWire.i32 0x15 28 1 (by decide) <|
      FieldsWire.i32 0x15 28 1 (by decide) <|
      FieldsWire.struct (rest := [0]) 0x5c 5 (by decide)
        (FieldsWire.i32 0x15 8 1 (by decide) <|
          FieldsWire.i32 0x15 2 1 (by decide) <|
          FieldsWire.i32 0x15 8 1 (by decide) <|
          FieldsWire.i32 0x15 0 1 (by decide) <|
          FieldsWire.i32 0x15 4 1 (by decide) <|
          FieldsWire.i32 0x15 0 1 (by decide) <|
          FieldsWire.bool 0x12 1 false (by decide) <|
          FieldsWire.struct (payload := [0]) (rest := [0]) 0x1c 1 (by decide)
            (.stop 0) (.stop 8)) (.stop 8)
  · simp [Fits, Value.Fits, FieldsFit, inner]
  · refine ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, inner, _, rfl, rfl, ?_⟩
    exact ⟨rfl, rfl, rfl, by decide, rfl, rfl, rfl, .inr rfl, by decide⟩

private theorem mask : Hybrid.Wire 1 4 [3, 11] [1, 1, 0, 1] := by
  let run := Hybrid.Run.packed 1 [11]
  have valid : run.Valid 1 := by simp [Hybrid.Run.Valid, run, Hybrid.Run.size, Hybrid.runLimit]
  have fits : run.Fits 4 := by decide
  have rest : Hybrid.Wire 1 (4 - run.size) [] [] := .empty
  have wire := Hybrid.Wire.next (by decide : 0 < 4) valid fits rest
  simpa [show run.wire 1 = [3, 11] by decide +kernel,
    show (run.values 1).take 4 = [1, 1, 0, 1] by decide +kernel] using wire

private theorem plainWire : Snapshot.FlatInt32Dictionary.V2.Mixed.PlainWire
    limits.plain source 133 ⟨"x", .optional⟩ 4 plain.metadata ⟨95, 133⟩ [b] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, rfl, rfl, by simp [plain],
    by simp [plain], ?_, ?_, rfl, by decide, ?_⟩
  · have h : sourceSlice source 95 119 = plainHeader := by decide +kernel
    exact ⟨by decide, by decide +kernel, by decide,
      .cons ⟨⟨by decide, rfl, by decide, rfl, rfl, by decide⟩, h ▸ header, by decide⟩ (.nil _)⟩
  · intro page mem
    cases List.mem_singleton.mp mem
    refine ⟨rfl, by decide +kernel, ⟨[1, 1, 0, 1], mask, rfl⟩, ?_⟩
    refine ⟨[[24, 0, 0, 0], [9, 0, 0, 0], [0, 0, 0, 0]], rfl, .cons ?_ (.cons ?_ (.cons ?_ .nil))⟩
    all_goals unfold FlatColumn.Expanded.Int32Word; decide +kernel
  · intro page mem
    cases List.mem_singleton.mp mem
    refine ⟨?_, by decide⟩
    constructor <;> decide +kernel

private theorem ordered : List.Forall₂ (GroupWire limits source 133 fields) metadata.rowGroups parts := by
  obtain ⟨d, i, p, w, _, _, _, _, _, accounted, _, _, _, decoded, _⟩ :=
    DictionaryChunk.V2.Snappy.Examples.chunk false tail
  have extended : DictionaryChunk.V2.Snappy.ColumnWire limits.dictionary source 133
      ⟨"x", .optional⟩ 8 compressed.metadata ⟨4, 95⟩ d [i, p] := {w with stop := by decide}
  have unique (j : Fin fields.length) : j = ⟨0, by decide⟩ := by
    apply Fin.ext
    have := j.isLt
    change j.val < 1 at this
    change j.val = 0
    omega
  refine .cons ?_ (.cons ?_ .nil)
  · intro j
    rw [unique j]
    refine ⟨compressed, .snappy ⟨4, 95⟩ d [i, p], rfl, ⟨extended, w.declared_iff.mpr accounted⟩, ?_⟩
    simpa [Chunk.slots, List.map_map, Function.comp_def] using Except.ok.inj (decoded.symm.trans w.slots.2.2.1)
  · intro j
    rw [unique j]
    exact ⟨plain, .uncompressed (.plain ⟨95, 133⟩ [b]), rfl, plainWire, rfl⟩

private theorem valid : Footer.FlatInt32Valid 133 32 metadata where
  version := .inr rfl
  depthFits := by decide
  schema := by
    refine ⟨_, _, rfl, rfl, rfl, .inl rfl, rfl, by decide, by decide, ?_⟩
    simp [fields, Footer.FlatType.physical]
  rows := rfl
  groups := by
    intro g mem
    simp only [metadata, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    all_goals refine ⟨by decide, by decide, rfl, ?_⟩
    all_goals simp [first, second, compressed, plain, DictionaryChunk.V2.Snappy.Examples.column,
      DictionaryChunk.V2.Snappy.Examples.stop, DictionaryChunk.V2.Fallback.Examples.column,
      DictionaryChunk.V2.Examples.column, Footer.ColumnBounds, Footer.OptionalInterval, Footer.DataInterval]

private def file : File limits where
  bytes := source
  footer := ⟨133, 230⟩
  metadata := metadata
  framed := by constructor <;> decide +kernel
  wire := by rw [show Footer.footerLength source = 97 by decide +kernel]; exact fileWire
  valid := valid
  root := "s"
  fields := fields
  shape := rfl
  parts := parts
  ordered := ordered

private theorem fits : file.Fits ⟨91, 89⟩ := by
  refine ⟨by decide +kernel, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · simp [file, metadata, first, second, fields, limits]
  · simp only [file, metadata, first, second, List.forall_mem_cons, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true]
    constructor <;> unfold WithinBudget <;> decide

private theorem layout : file.LayoutRead := by
  apply file.layout_iff.mp
  constructor
  · intro g hg i c hc u w
    simp only [file, metadata, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · cases List.mem_singleton.mp (List.mem_of_getElem? hc)
      have bad := (Chunk.Wire.frames (chunk := .uncompressed u) w).1
      change (1 : Int) = 0 at bad
      contradiction
    · cases List.mem_singleton.mp (List.mem_of_getElem? hc)
      cases u with
      | dictionary _ _ _ => cases w.first.leading
      | plain _ _ => simp [Snapshot.FlatInt32Dictionary.V2.Mixed.Layout.Declared,
          Snapshot.FlatInt32Dictionary.V2.Mixed.Layout.Covers, plain]
  · intro g hg
    simp only [file, metadata, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact ⟨rfl, .inr rfl⟩
    · exact ⟨rfl, .inl rfl⟩
  · exact ⟨[⟨4, 95⟩, ⟨95, 133⟩], by decide +kernel, by simp [WholeFile.Ordered.Codec.V2Plain.Layout.Separate]⟩

public theorem strict :
    (∃ f : File limits, f.bytes = source ∧ f.metadata = metadata ∧ f.Fits ⟨91, 89⟩ ∧ f.LayoutRead) ∧
    readAll limits ⟨91, 89⟩ source = .ok ⟨schema fields, ⟨parts.map AlignedColumns.ofRows, .eos⟩⟩ ∧
    (readAll limits ⟨91, 89⟩ source).collect = .ok ⟨⟨schema fields, parts.flatten⟩, .eos⟩ :=
  ⟨⟨file, rfl, rfl, fits, layout⟩, file.readAll_eos fits⟩

end Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.Fixture
