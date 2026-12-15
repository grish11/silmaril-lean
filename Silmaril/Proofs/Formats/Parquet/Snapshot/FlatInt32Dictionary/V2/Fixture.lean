module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.ExampleBytes
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Footer
import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Thms
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms
import Silmaril.Formats.ThriftCompact.Wire.Thms

namespace Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fixture

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Relational
open Snapshot.FlatInt32Dictionary Snapshot.FlatInt32Dictionary.V2 Snapshot.FlatInt32Dictionary.V2.Examples
open Page.HeaderWire ThriftCompact.Wire

private def dictionary (b : Bool) : DictionaryChunk.Dictionary :=
  let s := start b
  ⟨⟨⟨4, 4, none, .dictionary ⟨1, 0, none⟩⟩, ⟨s, s + 13⟩, ⟨s + 13, s + 17⟩⟩, #[value b]⟩

private def block (b : Bool) : DictionaryChunk.V2.Block :=
  let s := start b
  ⟨⟨⟨3, 3, none, .dataV2 ⟨1, 0, 1, 8, 0, 0, true⟩⟩, ⟨s + 17, s + 38⟩, ⟨s + 38, s + 41⟩⟩,
    true, .empty, 1, [2, 0], [0], [some (value b)]⟩

private theorem leading (b : Bool) : DictionaryWire {} dictionaryHeader (dictionary b).frame.value := by
  let inner : List (Int × Value) := [(1, .int .i32 1), (2, .int .i32 0)]
  refine ⟨inner, 1, none, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · exact FieldsWire.i32 21 4 1 (by decide) <|
      FieldsWire.i32 21 8 1 (by cases b <;> decide) <|
      FieldsWire.i32 21 8 1 (by cases b <;> decide) <|
      FieldsWire.struct (rest := [0]) 76 4 (by decide)
        (FieldsWire.i32 21 2 1 (by decide) (FieldsWire.i32 21 0 1 (by decide) (.stop 2))) (.stop 7)
  · simp [Fits, Value.Fits, FieldsFit, inner]

private theorem data (b : Bool) : HeaderV2Wire {} dataHeader (block b).frame.value := by
  let inner : List (Int × Value) :=
    [(1, .int .i32 1), (2, .int .i32 0), (3, .int .i32 1), (4, .int .i32 8),
      (5, .int .i32 0), (6, .int .i32 0)]
  refine ⟨[(1, .int .i32 3), (2, .int .i32 3), (3, .int .i32 3), (8, .struct inner)], ?_, ?_, ?_⟩
  · exact FieldsWire.i32 21 6 1 (by decide) <|
      FieldsWire.i32 21 6 1 (by decide) <|
      FieldsWire.i32 21 6 1 (by decide) <|
      FieldsWire.struct (rest := [0]) 92 5 (by decide)
        (FieldsWire.i32 21 2 1 (by decide) <|
          FieldsWire.i32 21 0 1 (by decide) <|
          FieldsWire.i32 21 2 1 (by decide) <|
          FieldsWire.i32 21 16 1 (by decide) <|
          FieldsWire.i32 21 0 1 (by decide) <|
          FieldsWire.i32 21 0 1 (by decide) (.stop 6)) (.stop 8)
  · simp [Fits, Value.Fits, FieldsFit, inner]
  · refine ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, inner, _, rfl, rfl, ?_⟩
    exact ⟨rfl, rfl, rfl, by decide, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩, by cases b <;> decide⟩

private theorem frames (b : Bool) :
    DictionaryFrames limits.dictionary.page source ⟨start b, start b + 41⟩
      (dictionary b).frame [(block b).frame] := by
  have dict : sourceSlice source (dictionary b).frame.header.start (dictionary b).frame.header.stop =
      dictionaryHeader := by cases b <;> decide +kernel
  have body : sourceSlice source (block b).frame.header.start (block b).frame.header.stop =
      dataHeader := by cases b <;> decide +kernel
  refine ⟨?_, ?_, ⟨?_, rfl, ?_, rfl, rfl, ?_⟩, dict ▸ leading b, ?_,
    .cons ⟨⟨?_, rfl, ?_, rfl, rfl, ?_⟩, body ▸ data b, ?_⟩ (.nil _)⟩
  all_goals cases b <;> decide +kernel

private theorem idZero : Hybrid.Wire 1 1 [2, 0] [0] := by
  let run := Hybrid.Run.repeated 1 0
  have wire := Hybrid.Wire.next (width := 1) (remaining := 1) (run := run)
    (by decide) (by unfold Hybrid.Run.Valid; decide) (by decide) .empty
  rw [show run.wire 1 ++ [] = [2, 0] by decide +kernel] at wire
  exact wire

private theorem col (b : Bool) :
    DictionaryChunk.V2.ColumnWire limits.dictionary source 86 ⟨"x", .required⟩ 1 (chunk b).metadata
      ⟨start b, start b + 41⟩ (dictionary b) [block b] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, rfl, ?_, frames b, ⟨none, rfl⟩, ?_,
    by simp, ?_, rfl, by decide, ?_, ?_, ?_⟩
  · cases b <;> decide
  · cases b <;> decide
  · cases b <;> decide
  · cases b <;> decide
  · refine ⟨[[if b then 9 else 7, 0, 0, 0]], by cases b <;> decide +kernel, .cons ?_ .nil⟩
    unfold FlatColumn.Expanded.Int32Word
    cases b <;> decide +kernel
  · intro p mem
    cases List.mem_singleton.mp mem
    exact ⟨rfl, by cases b <;> decide +kernel, ⟨rfl, rfl⟩, by cases b <;> decide, idZero, rfl⟩
  · cases b <;> decide
  · cases b <;> decide
  · intro p mem
    cases List.mem_singleton.mp mem
    constructor <;> cases b <;> decide +kernel

private theorem groupWire (b : Bool) : GroupWire limits source 86 fields (Examples.group b) (part b) := by
  intro i
  have : i.val = 0 := by have := i.isLt; change i.val < 1 at this; omega
  cases i with
  | mk i hi =>
    simp only at this
    subst i
    exact ⟨chunk b, _, dictionary b, [block b], rfl, col b, rfl⟩

private theorem valid : Footer.FlatInt32Valid 86 32 metadata where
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
    all_goals simp [Examples.group, chunk, start, Footer.ColumnBounds, Footer.OptionalInterval, Footer.DataInterval]

private def file : File limits where
  bytes := source
  footer := ⟨86, 179⟩
  metadata := metadata
  framed := by constructor <;> decide +kernel
  wire := by rw [show Footer.footerLength source = 93 by decide +kernel]; exact fileWire
  valid := valid
  root := "s"
  fields := fields
  shape := rfl
  parts := [part false, part true]
  ordered := .cons (groupWire false) (.cons (groupWire true) .nil)

private theorem fits : file.Fits := by
  refine ⟨by decide +kernel, by decide, by decide, by decide, by decide, ?_⟩
  simp [file, metadata, Examples.group, fields, limits]

public theorem twoGroups :
    (∃ f : File limits, f.bytes = source ∧ f.metadata = metadata ∧ f.Fits) ∧
    readAll limits (ToIpc.schema fields) source = .ok ⟨ToIpc.schema fields,
      ⟨[AlignedColumns.ofRows (part false), AlignedColumns.ofRows (part true)], .eos⟩⟩ :=
  ⟨⟨file, rfl, rfl, fits⟩, (file.readAll_eos fits).1⟩

public theorem wrongOffset :
    let c := { chunk true with metadata := { (chunk true).metadata with dataPageOffset := 63 } }
    Footer.ColumnBounds 86 c ∧ Internal.scanGroup limits source 86 fields
      { Examples.group true with columns := [c] } = .error (.column 0 "x" (.dictionary .dataOffset)) := by
  let c := { chunk true with metadata := { (chunk true).metadata with dataPageOffset := 63 } }
  have span : Page.columnSpan 86 c.metadata = some ⟨start true, start true + 41⟩ := rfl
  have refused : DictionaryChunk.scanColumn limits.dictionary source 86 ⟨"x", .required⟩ 1 c.metadata =
      .error .dataOffset := by
    simp only [DictionaryChunk.scanColumn, DictionaryChunk.Internal.scanColumnCore,
      DictionaryChunk.Internal.readCore, span, readChunk_dictionary (frames true)]
    rfl
  refine ⟨?_, ?_⟩
  · simp [chunk, start, Footer.ColumnBounds, Footer.DataInterval, Footer.OptionalInterval]
  · change Internal.scanGroup limits source 86 fields { Examples.group true with columns := [c] } = _
    simp only [Internal.scanGroup, fields, Examples.group, List.zip_cons_cons, List.zipIdx_cons,
      List.mapM_cons, Internal.readField, Internal.readColumn, Int.toNat_one, refused]
    rfl

end Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fixture
