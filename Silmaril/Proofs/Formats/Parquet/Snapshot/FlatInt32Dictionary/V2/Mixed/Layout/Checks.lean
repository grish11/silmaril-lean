module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Layout.Thms
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.ExampleBytes
import Silmaril.Formats.ThriftCompact.Wire.Thms
import all Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Fixture
import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Layout.Thms

namespace Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Layout.Checks

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Relational
open Snapshot.FlatInt32Dictionary Snapshot.FlatInt32Dictionary.V2.Mixed
open Snapshot.FlatInt32Dictionary.V2.Mixed.Examples
open Snapshot.FlatInt32Dictionary.V2.Examples (fields)
open WholeFile.Ordered.Codec.V2Plain.Layout (GroupTotals Separate DisjointChunks spans disjoint_iff)
open Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Fixture (file fits indexed indexedWire a b plainWire)

private theorem localLayout : file.LocalLayout := by
  constructor
  · intro g hg i c hc
    have only : i = ⟨0, by decide⟩ := by
      apply Fin.ext
      have := i.isLt
      change i.val < 1 at this
      change i.val = 0
      omega
    subst i
    have mem := List.mem_of_getElem? hc
    change g ∈ [V2.Examples.group false, group] at hg
    rcases List.mem_cons.mp hg with rfl | hg
    · cases List.mem_singleton.mp mem
      apply Layout.declared_of_wire indexedWire
      simp [Layout.Declared, Layout.Covers, indexed, V2.Fallback.Layout.Covers, V2.Examples.chunk]
    · cases List.mem_singleton.mp hg
      cases List.mem_singleton.mp mem
      apply Layout.declared_of_wire (chunk := .plain ⟨45, 95⟩ [a, b]) plainWire
      simp [Layout.Declared, Layout.Covers, chunk]
  · simp [file, metadata, group, chunk, V2.Examples.group, V2.Examples.chunk, GroupTotals]
  · refine ⟨[⟨4, 45⟩, ⟨45, 95⟩], by decide +kernel, ?_⟩
    unfold Separate
    decide

public theorem strict :
    (∃ f : File limits, f.bytes = source ∧ f.metadata = metadata ∧ f.LocalLayout ∧ f.LayoutRead) ∧
    readAll limits (ToIpc.schema fields) source =
      .ok ⟨ToIpc.schema fields, ⟨parts.map AlignedColumns.ofRows, .eos⟩⟩ := by
  obtain ⟨actual, eos, _⟩ := file.layout_eos localLayout fits
  exact ⟨⟨file, rfl, rfl, localLayout, actual⟩, eos⟩

public theorem wrong_expanded :
    let bad := { chunk with metadata := { chunk.metadata with totalUncompressedSize := 49 } }
    Footer.ColumnBounds 95 bad ∧
      ∃ v fs, Internal.readColumn limits source 95 ⟨"x", .required⟩ 2 bad = .ok v ∧
        v.cells.toList = [some 9, some (-3)] ∧
        Page.readChunk limits.plain.groups.page source ⟨45, 95⟩ = .ok fs ∧
        ¬ V2.Layout.Accounted bad.metadata fs := by
  intro bad
  have w : (Chunk.plain ⟨45, 95⟩ [a, b]).Wire limits source 95 ⟨"x", .required⟩ 2 bad.metadata :=
    { plainWire with stored := rfl }
  obtain ⟨v, read, slots⟩ := readColumn_wire (c := bad) w
  refine ⟨by simp [bad, chunk, Footer.ColumnBounds, Footer.DataInterval, Footer.OptionalInterval],
    v, _, read, slots, w.frames.2.2.2.1, ?_⟩
  rw [← Layout.declared_iff w]
  simp [Layout.Declared, bad, chunk]

public theorem boundaries :
    GroupTotals { group with totalCompressedSize := some 50 } ∧
    ¬ GroupTotals { group with totalCompressedSize := some 49 } ∧
    ¬ GroupTotals { group with totalByteSize := 49 } ∧
    DisjointChunks 95 [group, V2.Examples.group false] ∧
    ¬ DisjointChunks 95 [V2.Examples.group false, group, group] := by
  have rev : spans 95 [group, V2.Examples.group false] = some [⟨45, 95⟩, ⟨4, 45⟩] := by decide +kernel
  have dup : spans 95 [V2.Examples.group false, group, group] =
      some [⟨4, 45⟩, ⟨45, 95⟩, ⟨45, 95⟩] := by decide +kernel
  rw [disjoint_iff rev, disjoint_iff dup]
  unfold GroupTotals Separate
  decide +kernel

open DictionaryChunk.V2.Fallback (PlainBlock)
open Page.HeaderWire ThriftCompact.Wire

private def zeroBytes : List UInt8 :=
  [21, 6, 21, 0, 21, 0, 92, 21, 0, 21, 0, 21, 0, 21, 0, 21, 0, 21, 0, 0, 0]

private def zero : PlainBlock :=
  ⟨⟨⟨0, 0, none, .dataV2 ⟨0, 0, 0, 0, 0, 0, true⟩⟩, ⟨4, 25⟩, ⟨25, 25⟩⟩, true, .empty, [], []⟩

private theorem zeroHeader : HeaderV2Wire {} zeroBytes zero.frame.value := by
  let inner : List (Int × Value) :=
    [(1, .int .i32 0), (2, .int .i32 0), (3, .int .i32 0), (4, .int .i32 0),
      (5, .int .i32 0), (6, .int .i32 0)]
  refine ⟨[(1, .int .i32 3), (2, .int .i32 0), (3, .int .i32 0), (8, .struct inner)], ?_, ?_, ?_⟩
  · exact FieldsWire.i32 21 6 1 (by decide) <|
      FieldsWire.i32 21 0 1 (by decide) <|
      FieldsWire.i32 21 0 1 (by decide) <|
      FieldsWire.struct (rest := [0]) 92 5 (by decide)
        (FieldsWire.i32 21 0 1 (by decide) <|
          FieldsWire.i32 21 0 1 (by decide) <|
          FieldsWire.i32 21 0 1 (by decide) <|
          FieldsWire.i32 21 0 1 (by decide) <|
          FieldsWire.i32 21 0 1 (by decide) <|
          FieldsWire.i32 21 0 1 (by decide) (.stop 6)) (.stop 8)
  · simp [Fits, Value.Fits, FieldsFit, inner]
  · refine ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, inner, _, rfl, rfl, ?_⟩
    exact ⟨rfl, rfl, rfl, by decide, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩, by decide⟩

public theorem zero_rows :
    ∃ (s : Bytes) (c : Footer.ColumnChunk) (f : Page.Frame) (v : FlatScan.ColumnValues 0),
      c.metadata.dictionaryPageOffset = none ∧ c.metadata.encodings = [] ∧
      Page.columnSpan 25 c.metadata = some ⟨4, 25⟩ ∧
      f.value = ⟨0, 0, none, .dataV2 ⟨0, 0, 0, 0, 0, 0, true⟩⟩ ∧
      f.header = ⟨4, 25⟩ ∧ f.payload = ⟨25, 25⟩ ∧
      Page.readChunk limits.plain.groups.page s ⟨4, 25⟩ = .ok [f] ∧
      Internal.readColumn limits s 25 ⟨"x", .optional⟩ 0 c = .ok v ∧ v.cells.toList = [] ∧
      ¬ V2.Layout.Accounted c.metadata [f] ∧ V2.Layout.Accounted { c.metadata with encodings := [0] } [f] := by
  let s := Bytes.ofList ([80, 65, 82, 49] ++ zeroBytes)
  let c : Footer.ColumnChunk :=
    ⟨0, ⟨.int32, [], ["x"], 0, 0, 21, 21, 4, none, none, none, none⟩, none, none, none, none⟩
  let ch := Chunk.plain ⟨4, 25⟩ [zero]
  have w : ch.Wire limits s 25 ⟨"x", .optional⟩ 0 c.metadata := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, rfl, rfl,
      by simp [c], by simp, ?_, ?_, rfl, by decide, ?_⟩
    · have src : sourceSlice s 4 25 = zeroBytes := by decide +kernel
      exact ⟨by decide, by decide +kernel, by decide,
        .cons ⟨⟨by decide, rfl, by decide, rfl, rfl, by decide⟩, src ▸ zeroHeader, by decide⟩ (.nil _)⟩
    · intro p hp
      cases List.mem_singleton.mp hp
      exact ⟨rfl, by decide +kernel, ⟨[], .empty, rfl⟩, ⟨[], rfl, .nil⟩⟩
    · intro p hp
      cases List.mem_singleton.mp hp
      refine ⟨?_, by decide⟩
      constructor <;> decide +kernel
  obtain ⟨v, read, slots⟩ := readColumn_wire w
  refine ⟨s, c, zero.frame, v, rfl, rfl, w.frames.2.2.1, rfl, rfl, rfl,
    w.frames.2.2.2.1, read, slots, ?_, ?_⟩
  · intro h
    have := ((Layout.declared_iff w).mpr h).1.1
    simp [c] at this
  · refine ⟨(Layout.covers_iff w [0]).mp ?_, rfl, rfl⟩
    simp [Layout.Covers, ch]

end Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Layout.Checks
