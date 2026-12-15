module

public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Lz4Raw.Thms
public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Lz4Raw.ExampleBytes
import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Examples
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import Silmaril.Formats.ThriftCompact.Wire.Thms
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms
import Silmaril.Prelude.Bytes.Digits.Thms

namespace Silmaril.Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.Lz4Raw

open Silmaril.Formats Silmaril.Formats.Parquet
open ByteStreamSplitPage.V2Int64 (Lanes)
open ByteStreamSplitPage.V2Int64.Lz4Raw ByteStreamSplitPage.V2Int64.Lz4Raw.Examples
open ByteStreamSplitPage.V2Int64.Examples (definitions rows nulls layout framing leaf)
open Page.HeaderWire ThriftCompact.Wire

private theorem compact (opt : Bool) (flag : Option Bool) :
    HeaderV2Wire {} (header opt flag) (frame opt flag).value := by
  let inner : List (Int × Value) :=
    [(1, .int .i32 (rows opt)), (2, .int .i32 (nulls opt .original)), (3, .int .i32 (rows opt)), (4, .int .i32 9),
     (5, .int .i32 (definitions opt .original).length), (6, .int .i32 0)] ++
      flag.toList.map (fun b => (7, .bool b)) ++ [(8, .struct [])]
  refine ⟨[(1, .int .i32 3), (2, .int .i32 (output opt flag)), (3, .int .i32 (stored opt)),
    (8, .struct inner)], ?_, ?_, ?_⟩
  · have ending : FieldsWire ({} : Page.HeaderLimits).varintMode 6 (detailEnd flag)
        (flag.toList.map (fun b => (7, Value.bool b)) ++ [(8, .struct [])]) := by
      cases flag with
      | none =>
        exact FieldsWire.struct (payload := [0]) (rest := [0]) 0x2c 2 (by decide) (.stop 0) (.stop 8)
      | some b =>
        exact FieldsWire.bool (if b then 0x11 else 0x12) 1 b (by cases b <;> decide) <|
          FieldsWire.struct (payload := [0]) (rest := [0]) 0x1c 1 (by decide) (.stop 0) (.stop 8)
    exact FieldsWire.i32 0x15 6 1 (by decide) <|
      FieldsWire.i32 0x15 (UInt8.ofNat (2 * output opt flag)) 1
        (by cases opt <;> rcases flag with _ | (_ | _) <;> decide) <|
      FieldsWire.i32 0x15 (UInt8.ofNat (2 * stored opt)) 1 (by cases opt <;> decide) <|
      FieldsWire.struct (previous := 3) (inner := inner) (rest := [0]) 0x5c 5 (by decide)
        (FieldsWire.i32 0x15 (if opt then 10 else 8) 1 (by cases opt <;> decide) <|
          FieldsWire.i32 0x15 (UInt8.ofNat (2 * nulls opt .original)) 1 (by cases opt <;> decide) <|
          FieldsWire.i32 0x15 (if opt then 10 else 8) 1 (by cases opt <;> decide) <|
          FieldsWire.i32 0x15 18 1 (by decide) <|
          FieldsWire.i32 0x15 (UInt8.ofNat (2 * (definitions opt .original).length)) 1 (by cases opt <;> decide) <|
          FieldsWire.i32 0x15 0 1 (by decide) ending) (.stop 8)
  · cases flag <;> simp [Fits, Value.Fits, FieldsFit, inner]
  · refine ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, inner, _, rfl, rfl, ?_⟩
    rcases flag with _ | (_ | _)
    all_goals
      refine ⟨rfl, rfl, rfl, by cases opt <;> decide, rfl, rfl, rfl, ?_, by cases opt <;> decide⟩
      first | exact .inl ⟨rfl, rfl⟩ | exact .inr rfl

private theorem framed (tail : List UInt8) (opt : Bool) (flag : Option Bool)
    (suffix : List UInt8) (same : suffix.length = packed.length) :
    ChunkFrames framing (source tail opt flag suffix) (span opt flag) [frame opt flag] := by
  refine ⟨?_, ?_, by simp [framing], .cons ⟨?_, ?_, ?_⟩ (.nil _)⟩
  · cases flag <;> simp [span, start] <;> omega
  · cases flag <;> simp [span, source, stored, start, header, detailEnd] <;> omega
  · cases flag <;> constructor <;> simp [frame, span, start]
  · simp only [sourceSlice, source, Bytes.toList_ofList]
    cases flag <;> exact compact opt _
  · cases flag <;> simp [framing, frame, span, start]

/-- Four literals, an overlapping match of length 23 at distance 4, then five literals. -/
private theorem block : PageBody.Expands .lz4Raw packed expanded := by
  let lo : List UInt8 := [0, 255, 0, 0]
  let hi : List UInt8 := [0, 128, 127, 0, 0]
  refine ⟨.more ⟨lo, 4, 23⟩ (.final hi), ?_, ?_⟩
  · exact .more (token := 79) (lo := 4) (hi := 0) (literals := lo) (matchCode := 19)
      (.short 4 (by decide)) (.long (.stop 4 (by decide)))
      (.final (token := 80) (literals := hi) (.short 5 (by decide)) (by decide))
  · rw [show expanded = Compression.Deflate.copyBack 4 lo 23 ++ hi by decide +kernel]
    exact .more (by decide) (by decide) (.final (by decide))

private theorem levels : Hybrid.Wire 1 5 [3, 29] [1, 0, 1, 1, 1] := by
  let run := Hybrid.Run.packed 1 [29]
  have valid : run.Valid 1 := by simp [Hybrid.Run.Valid, run, Hybrid.Run.size, Hybrid.runLimit]
  have fits : run.Fits 5 := by decide
  have values : (run.values 1).take 5 = [1, 0, 1, 1, 1] := by decide +kernel
  have wire : run.wire 1 = [3, 29] := by decide +kernel
  simpa only [wire, values, List.append_nil] using
    Hybrid.Wire.next (by decide : 0 < 5) valid fits (.empty : Hybrid.Wire 1 (5 - run.size) [] [])

private theorem laneOrder : Lanes expanded ((words false).filterMap id) := by
  let bytes := (((words false).filterMap id).map Int64.toUInt64).map Plain.writeUInt64Word
  have index : ∀ i : Fin 4, ∀ j : Fin 8, bytes[i.val][j.val]? = expanded[j.val * 4 + i.val]? := by
    decide +kernel
  refine ⟨by decide, List.length_map .., ?_, ?_⟩
  · intro i hi
    rw [List.getElem_map, Plain.writeUInt64Word, KBytes.length_unpack]
  · intro i hi j hj
    rw [Bytes.toList_ofList]
    exact index ⟨i, hi⟩ ⟨j, hj⟩

private theorem sections (tail : List UInt8) (opt : Bool) (flag : Option Bool) :
    Sections (limits opt flag).page (layout opt) (source tail opt flag) (frame opt flag)
      ((words opt).map Option.isSome) (if flag.getD true then expanded else packed) := by
  refine ⟨.ofList (definitions opt .original), if opt then .optional else .required, flag.getD true,
    packed, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases opt <;> rcases flag with _ | (_ | _) <;> rfl
  · simp only [FlatColumn.frameBody, Footer.fileBytes, Bytes.toList, ByteArray.data_extract,
      Array.toList_extract, List.extract_eq_take_drop]
    change sourceSlice (source tail opt flag) (start flag) (start flag + stored opt) = _
    simp only [sourceSlice, source, Bytes.toList_ofList]
    cases opt <;> cases flag <;> rfl
  · cases flag.getD true
    · rfl
    · exact block
  · cases opt <;> rfl
  · cases opt
    · exact ⟨rfl, rfl⟩
    · exact ⟨_, levels, rfl⟩
  · cases opt <;> rcases flag with _ | (_ | _) <;> decide

public theorem compressed (tail : List UInt8) (opt : Bool) (flag : Option Bool)
    (on : flag.getD true = true) :
    let s := source tail opt flag
    let f := frame opt flag
    ChunkFrames framing s (span opt flag) [f] ∧
    FrameSlots (limits opt flag) (layout opt) s f (words opt) ∧
    Page.readChunk framing s (span opt flag) = .ok [f] ∧
    ∃ a, FlatColumn.pageParameters (layout opt) 7 f.value = some a ∧
      ByteStreamSplitPage.decode (leaf opt) .int64 a (limits opt flag) (FlatColumn.frameBody s f) =
        .ok ⟨.int64, words opt⟩ := by
  have chain := framed tail opt flag packed rfl
  have parts := sections tail opt flag
  simp only [on, ↓reduceIte] at parts
  have w : FrameSlots (limits opt flag) (layout opt) (source tail opt flag) (frame opt flag) (words opt) := by
    refine ⟨⟨expanded, parts, ?_⟩, ?_, ?_, ?_⟩
    · cases opt <;> exact laneOrder
    all_goals cases opt <;> simp only [limits] <;> decide
  exact ⟨chain, w, Page.HeaderWire.readChunk_wire chain, (decode_wire (leaf := leaf opt) rfl rfl w).2⟩

public theorem false_flag (tail : List UInt8) (opt : Bool) :
    let s := source tail opt (some false)
    let f := frame opt (some false)
    ChunkFrames framing s (span opt (some false)) [f] ∧ Page.readChunk framing s (span opt (some false)) = .ok [f] ∧
    ∃ a, FlatColumn.pageParameters (layout opt) 7 f.value = some a ∧
      ByteStreamSplitPage.decode (leaf opt) .int64 a (limits opt (some false)) (FlatColumn.frameBody s f) =
        .error (.scalar .truncated) := by
  have chain := framed tail opt (some false) packed rfl
  refine ⟨chain, Page.HeaderWire.readChunk_wire chain, ?_⟩
  have failed := wrong_extent (leaf := leaf opt) (l := limits opt (some false)) rfl rfl
    (sections tail opt (some false)) (Nat.le_refl _) (by cases opt <;> decide)
    (by cases opt <;> decide) (by cases opt <;> decide)
  cases opt <;> exact failed

public theorem bad_offset (tail : List UInt8) :
    let s := source tail false (some true) badOffset
    let f := frame false (some true)
    ChunkFrames framing s (span false (some true)) [f] ∧
    Page.readChunk framing s (span false (some true)) = .ok [f] ∧
    ∃ a, FlatColumn.pageParameters .required 7 f.value = some a ∧
      ByteStreamSplitPage.decode (leaf false) .int64 a (limits false (some true)) (FlatColumn.frameBody s f) =
        .error (.page (.payload (.malformed .lz4Raw))) := by
  have chain := framed tail false (some true) badOffset rfl
  refine ⟨chain, Page.HeaderWire.readChunk_wire chain, _, rfl, ?_⟩
  have body : FlatColumn.frameBody (source tail false (some true) badOffset) (frame false (some true)) =
      Bytes.ofList badOffset := by
    apply Bytes.ext
    simp only [FlatColumn.frameBody, Footer.fileBytes, Bytes.toList, ByteArray.data_extract,
      Array.toList_extract, List.extract_eq_take_drop]
    change sourceSlice (source tail false (some true) badOffset) 28 42 = _
    simp only [sourceSlice, source, Bytes.toList_ofList]
    rfl
  rw [body]
  cbv
  simp

public theorem raw (tail : List UInt8) (opt : Bool) :
    let s := ByteStreamSplitPage.V2Int64.Examples.source tail opt .original
    let f := ByteStreamSplitPage.V2Int64.Examples.frame opt .original
    let l := ByteStreamSplitPage.V2Int64.Examples.limits opt .original
    let xs := ByteStreamSplitPage.V2Int64.Examples.slots opt
    ChunkFrames framing s (ByteStreamSplitPage.V2Int64.Examples.span opt .original) [f] ∧
    FrameSlots l (layout opt) s f xs ∧
    ∃ a, FlatColumn.pageParameters (layout opt) 7 f.value = some a ∧
      ByteStreamSplitPage.decode (leaf opt) .int64 a l (FlatColumn.frameBody s f) = .ok ⟨.int64, xs⟩ := by
  obtain ⟨chain, slots, _⟩ := ByteStreamSplitPage.V2Int64.Examples.original tail opt
  have w := of_raw slots rfl rfl
  exact ⟨chain, w, (decode_wire (leaf := leaf opt) rfl rfl w).2⟩

public theorem all_null (tail : List UInt8) :
    let s := ByteStreamSplitPage.V2Int64.Examples.source tail true .empty
    let f := ByteStreamSplitPage.V2Int64.Examples.frame true .empty
    let l := ByteStreamSplitPage.V2Int64.Examples.limits true .empty
    ChunkFrames framing s (ByteStreamSplitPage.V2Int64.Examples.span true .empty) [f] ∧
    FrameSlots l .optional s f (List.replicate 5 none) ∧
    ∃ a, FlatColumn.pageParameters .optional 7 f.value = some a ∧
      ByteStreamSplitPage.decode (leaf true) .int64 a l (FlatColumn.frameBody s f) =
        .ok ⟨.int64, List.replicate 5 none⟩ := by
  obtain ⟨chain, slots, _⟩ := ByteStreamSplitPage.V2Int64.Examples.all_null tail
  have w := of_raw slots rfl rfl
  exact ⟨chain, w, (decode_wire (leaf := leaf true) rfl rfl w).2⟩

public theorem one_short (tail : List UInt8) (opt : Bool) :
    let f := frame opt (some true)
    let body := FlatColumn.frameBody (source tail opt (some true)) f
    let l := limits opt (some true)
    ∃ a, FlatColumn.pageParameters (layout opt) 7 f.value = some a ∧
      ByteStreamSplitPage.decode (leaf opt) .int64 a { l with page.compressedBytes := stored opt - 1 } body =
        .error (.page (.payload .compressedLimit)) ∧
      ByteStreamSplitPage.decode (leaf opt) .int64 a { l with page.uncompressedBytes := output opt (some true) - 1 }
        body = .error (.page (.payload .outputLimit)) := by
  have w := (compressed tail opt (some true) rfl).2.1
  obtain ⟨a, ha, left, _⟩ := short_caps (leaf := leaf opt) rfl rfl w (stored opt - 1)
  obtain ⟨b, hb, _, right⟩ := short_caps (leaf := leaf opt) rfl rfl w (output opt (some true) - 1)
  cases Option.some.inj (ha.symm.trans hb)
  exact ⟨a, ha, left (by cases opt <;> decide), right (by cases opt <;> decide)⟩

end Silmaril.Proofs.Formats.Parquet.ByteStreamSplitPage.V2Int64.Lz4Raw
