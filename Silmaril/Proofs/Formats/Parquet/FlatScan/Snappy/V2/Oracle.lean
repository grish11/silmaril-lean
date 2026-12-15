module

public import Silmaril.Formats.Parquet.FlatScan.Snappy.V2.ExampleBytes
public import Silmaril.Formats.Parquet.FlatScan.Snappy.V2.Thms
import all Silmaril.Formats.Parquet.FlatScan.Snappy.V2.Checked.Defs
import Silmaril.Formats.ThriftCompact.Wire.Thms

namespace Silmaril.Proofs.Formats.Parquet.FlatScan.Snappy.V2.Oracle

open Silmaril.Formats Silmaril.Formats.Parquet
open FlatScan.Snappy.V2 FlatScan.Snappy.V2.Examples
open DictionaryChunk.V2.Snappy (Data)
open Page.HeaderWire ThriftCompact.Wire

private def word : List UInt8 := [5, 0, 0, 0]

private def a : Data :=
  ⟨⟨⟨30, 11, none, .dataV2 ⟨8, 1, 8, 0, 2, 0, true⟩⟩, ⟨4, 28⟩, ⟨28, 39⟩⟩,
    true, 0, .ofList [3, 253], packed, (List.replicate 7 word).flatten, slots.take 8⟩

private def b : Data :=
  ⟨⟨⟨14, 14, none, .dataV2 ⟨4, 1, 4, 0, 2, 0, false⟩⟩, ⟨39, 63⟩, ⟨63, 77⟩⟩,
    false, 0, .ofList [3, 11], raw, raw, slots.drop 8⟩

private theorem headers (c : Bool) : HeaderV2Wire {} (header c) (if c then a else b).frame.value := by
  let n : Int := if c then 8 else 4
  let inner : List (Int × Value) :=
    [(1, .int .i32 n), (2, .int .i32 1), (3, .int .i32 n), (4, .int .i32 0),
     (5, .int .i32 2), (6, .int .i32 0), (7, .bool c), (8, .struct [])]
  refine ⟨[(1, .int .i32 3), (2, .int .i32 (if c then 30 else 14)),
    (3, .int .i32 (if c then 11 else 14)), (8, .struct inner)], ?_, ?_, ?_⟩
  · cases c <;>
      exact FieldsWire.i32 0x15 6 1 (by decide) <|
        FieldsWire.i32 0x15 _ 1 (by decide) <|
        FieldsWire.i32 0x15 _ 1 (by decide) <|
        FieldsWire.struct (rest := [0]) 0x5c 5 (by decide)
          (FieldsWire.i32 0x15 _ 1 (by decide) <|
            FieldsWire.i32 0x15 2 1 (by decide) <|
            FieldsWire.i32 0x15 _ 1 (by decide) <|
            FieldsWire.i32 0x15 0 1 (by decide) <|
            FieldsWire.i32 0x15 4 1 (by decide) <|
            FieldsWire.i32 0x15 0 1 (by decide) <|
            FieldsWire.bool _ 1 _ (by decide) <|
            FieldsWire.struct (payload := [0]) (rest := [0]) 0x1c 1 (by decide)
              (.stop 0) (.stop 8)) (.stop 8)
  · simp [Fits, Value.Fits, FieldsFit, inner]
  · cases c <;> refine ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, inner, _, rfl, rfl, ?_⟩
    all_goals exact ⟨rfl, rfl, rfl, by decide, rfl, rfl, rfl, .inr rfl, by decide⟩

private theorem framed (tail : List UInt8) :
    ChunkFrames limits.page (source tail) ⟨4, 77⟩ [a.frame, b.frame] := by
  refine ⟨by decide, ?_, by decide, .cons ⟨?_, ?_, by decide⟩ (.cons ⟨?_, ?_, by decide⟩ (.nil 77))⟩
  · simp [source, header, packed, raw]
  · constructor <;> decide
  · simp only [sourceSlice, source, Bytes.toList_ofList]
    exact headers true
  · constructor <;> decide
  · simp only [sourceSlice, source, Bytes.toList_ofList]
    exact headers false

-- One literal word, followed by a 24-byte overlapping copy at distance four.
private theorem block : Compression.Snappy.Wire.Decodes packed a.expanded := by
  refine ⟨⟨28, [.literal word, .copy 4 24]⟩,
    ⟨[28], [12, 5, 0, 0, 0, 94, 4, 0], rfl, ⟨.last 28 (by decide), by decide⟩, ?_, rfl⟩, ?_⟩
  · exact .cons (.literalShort (tag := 12) (bytes := word) (by decide) (by decide) rfl)
      (.cons (.copy2 (tag := 94) (offset := [4, 0]) (by decide) rfl) .nil)
  · rw [show a.expanded = Compression.Deflate.copyBack 4 word 24 by decide +kernel]
    exact .cons (.literal word) (.cons (.copy 24 (by decide) (by decide)) (.nil _))

private theorem levels {n : Nat} {byte : UInt8} {xs : List Nat} (pos : 0 < n) (small : n ≤ 8)
    (values : ((Hybrid.Run.packed 1 [byte]).values 1).take n = xs) :
    Hybrid.Wire 1 n [3, byte] xs := by
  let run := Hybrid.Run.packed 1 [byte]
  have valid : run.Valid 1 := by simp [Hybrid.Run.Valid, run, Hybrid.Run.size, Hybrid.runLimit]
  have fits : run.Fits n := by change 8 ≤ n + 7; omega
  have rest : Hybrid.Wire 1 (n - run.size) [] [] := by
    rw [show n - run.size = 0 from Nat.sub_eq_zero_of_le small]
    exact .empty
  simpa [run, Hybrid.Run.wire, show Hybrid.uleb 3 = [3] by decide +kernel, values] using
    Hybrid.Wire.next pos valid fits rest

private theorem payload (tail : List UInt8) (f : Page.Frame) :
    (DictionaryChunk.body (source tail) f).toList = sourceSlice (source tail) f.payload.start f.payload.stop := by
  simp [DictionaryChunk.body, Footer.fileBytes, Bytes.toList, ByteArray.data_extract, Array.toList_extract,
    List.extract_eq_take_drop, sourceSlice]

private theorem witnessed (tail : List UInt8) :
    ColumnWire limits pages (source tail) 77 ⟨"x", .optional⟩ 12 column.metadata ⟨4, 77⟩ [a, b] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, rfl, rfl,
    by simp [column], by simp [column], framed tail, ?_, rfl, by decide⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  constructor
  · refine ⟨rfl, ⟨rfl, ?_, ⟨[1, 0, 1, 1, 1, 1, 1, 1], ?_, rfl⟩, block, .inl ⟨rfl, ?_⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [payload]; simp only [sourceSlice, source, Bytes.toList_ofList]; rfl
    · exact levels (n := 8) (byte := 253) (by decide) (by decide) (by decide +kernel)
    · have five : FlatColumn.Expanded.Int32Word word 5 := by unfold FlatColumn.Expanded.Int32Word; decide +kernel
      exact ⟨List.replicate 7 word, rfl,
        .cons five (.cons five (.cons five (.cons five (.cons five (.cons five (.cons five .nil))))))⟩
    all_goals decide +kernel
  · refine ⟨rfl, ⟨rfl, ?_, ⟨[1, 1, 0, 1], ?_, rfl⟩, rfl, .inl ⟨rfl, ?_⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [payload]; simp only [sourceSlice, source, Bytes.toList_ofList]; rfl
    · exact levels (n := 4) (byte := 11) (by decide) (by decide) (by decide +kernel)
    · refine ⟨[[24, 0, 0, 0], [9, 0, 0, 0], [0, 0, 0, 0]], rfl, .cons ?_ (.cons ?_ (.cons ?_ .nil))⟩
      all_goals unfold FlatColumn.Expanded.Int32Word; decide +kernel
    all_goals decide +kernel

public theorem chunk (tail : List UInt8) :
    (∃ i j : Data, ColumnWire limits pages (source tail) 77 ⟨"x", .optional⟩ 12 column.metadata ⟨4, 77⟩ [i, j] ∧
      Declared column.metadata [i, j] ∧ i.compressed = true ∧ j.compressed = false ∧
      storedBytes [i, j] = 73 ∧ expandedBytes [i, j] = 92 ∧ i.slots ++ j.slots = slots) ∧
    ∃ v, scanColumn limits pages 73 92 (source tail) 77 ⟨"x", .optional⟩ 12 column = .ok v ∧
      v.cells.toList = slots := by
  have w := witnessed tail
  have decl : Declared column.metadata [a, b] := ⟨by simp [column], by simp [column], rfl⟩
  exact ⟨⟨a, b, w, decl, rfl, rfl, rfl, rfl, rfl⟩, scanColumn_wire w decl (le_refl _) (le_refl _)⟩

public theorem boundaries (tail : List UInt8) :
    let run := fun stored expanded m =>
      scanColumn limits pages stored expanded (source tail) 77 ⟨"x", .optional⟩ 12 { column with metadata := m }
    run 72 92 column.metadata = .error .storedLimit ∧
      run 73 91 column.metadata = .error .expandedLimit ∧
      run 73 92 { column.metadata with totalUncompressedSize := 91 } = .error .expandedSize ∧
      run 73 92 { column.metadata with encodings := [0] } = .error .declarations := by
  dsimp only
  refine ⟨rfl, rfl, ?_, ?_⟩
  all_goals
    unfold scanColumn
    dsimp only
    rw [show Page.columnSpan 77 _ = some ⟨4, 77⟩ by rfl]
    simp only [(witnessed tail).framed.2.1]
    rfl

end Silmaril.Proofs.Formats.Parquet.FlatScan.Snappy.V2.Oracle
