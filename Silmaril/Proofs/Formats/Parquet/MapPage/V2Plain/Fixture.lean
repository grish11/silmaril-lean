module

public import Silmaril.Formats.Parquet.MapPage.V2Plain.Thms
import Silmaril.Formats.ThriftCompact.Wire.Thms

namespace Silmaril.Proofs.Formats.Parquet.MapPage.V2Plain.Fixture

open Silmaril.Formats Parquet MapPage.V2Plain Page.HeaderWire ThriftCompact.Wire
open ListPage (rowEvents)

local notation "items₀" => ([none, some [], some [(1, none)],
  some [(Int32.minValue, some Int32.maxValue), (0, none), (Int32.minValue, none)],
  some [(Int32.maxValue, some Int32.minValue)]] : List Row)
local notation "ks₀" => (List.map keys items₀)
local notation "vs₀" => (fun swap : Bool => ite (swap = true)
  (some [] :: none :: List.drop 2 (List.map values items₀)) (List.map values items₀))

local notation "key₀" => (Leaf.mk ⟨4, 53⟩ ⟨24, 1, {}⟩ ⟨25, 5, ⟨7, 3⟩⟩)
local notation "value₀" => (Leaf.mk ⟨53, 90⟩ ⟨24, 1, {}⟩ ⟨13, 5, ⟨7, 3⟩⟩)
local notation "ki" => (Page.DataV2.mk 7 2 5 0 3 2 false)
local notation "vi" => (Page.DataV2.mk 7 5 5 0 3 2 false)
local notation "kf" => (Page.Frame.mk (Page.Header.mk 25 25 none (Page.Kind.dataV2 ki)) ⟨4, 28⟩ ⟨28, 53⟩)
local notation "vf" => (Page.Frame.mk (Page.Header.mk 13 13 none (Page.Kind.dataV2 vi)) ⟨53, 77⟩ ⟨77, 90⟩)
local notation "header₀" => (fun size nulls : UInt8 =>
  [21, 6, 21, size, 21, size, 92, 21, 14, 21, nulls, 21, 10, 21, 0, 21, 6, 21, 4, 18, 28, 0, 0, 0])
local notation "kw" => ([1, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 128, 255, 255, 255, 127] : List UInt8)
local notation "vw" => ([255, 255, 255, 127, 0, 0, 0, 128] : List UInt8)
local notation "defs₀" => (fun swap : Bool => ([3, ite (swap = true) 225 228, 58] : List UInt8))
local notation "source₀" => (fun swap tail => Bytes.ofList
  ([80, 65, 82, 49] ++ header₀ 50 4 ++ [3, 48, 3, 164, 42] ++ kw ++
    header₀ 26 10 ++ [3, 48] ++ defs₀ swap ++ vw ++ tail))

private theorem compact (k : Bool) :
    HeaderV2Wire {} (header₀ (if k then 50 else 26) (if k then 4 else 10))
      (if k then (kf).value else (vf).value) := by
  let n : Int := if k then 25 else 13
  let inner : List (Int × Value) :=
    [(1, .int .i32 7), (2, .int .i32 (if k then 2 else 5)), (3, .int .i32 5), (4, .int .i32 0),
      (5, .int .i32 3), (6, .int .i32 2), (7, .bool false), (8, .struct [])]
  refine ⟨[(1, .int .i32 3), (2, .int .i32 n), (3, .int .i32 n), (8, .struct inner)], ?_, ?_, ?_⟩
  · exact FieldsWire.i32 0x15 6 1 (by decide) <|
      FieldsWire.i32 0x15 (if k then 50 else 26) 1 (by cases k <;> decide) <|
      FieldsWire.i32 0x15 (if k then 50 else 26) 1 (by cases k <;> decide) <|
      FieldsWire.struct (rest := [0]) 0x5c 5 (by decide)
        (FieldsWire.i32 0x15 14 1 (by decide) <|
         FieldsWire.i32 0x15 (if k then 4 else 10) 1 (by cases k <;> decide) <|
         FieldsWire.i32 0x15 10 1 (by decide) <|
         FieldsWire.i32 0x15 0 1 (by decide) <|
         FieldsWire.i32 0x15 6 1 (by decide) <|
         FieldsWire.i32 0x15 4 1 (by decide) <|
         FieldsWire.bool 0x12 1 false (by decide) <|
         FieldsWire.struct (payload := [0]) (rest := [0]) 0x1c 1 (by decide)
           (.stop 0) (.stop 8)) (.stop 8)
  · simp [Fits, Value.Fits, FieldsFit, inner]
  · cases k <;> refine ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, inner, _, rfl, rfl, ?_⟩
    all_goals exact ⟨rfl, rfl, rfl, by decide, rfl, rfl, rfl, .inr rfl, by decide⟩

private theorem packed (width : Nat) (bytes : List UInt8) (xs : List Nat)
    (len : bytes.length = width)
    (bits : ((Hybrid.Run.packed 1 bytes).values width).take 7 = xs) :
    Hybrid.Wire width 7 (3 :: bytes) xs := by
  let run := Hybrid.Run.packed 1 bytes
  have valid : run.Valid width := by simp [Hybrid.Run.Valid, run, Hybrid.Run.size, Hybrid.runLimit, len]
  have fits : run.Fits 7 := by simp [run, Hybrid.Run.Fits]
  have wire : run.wire width = 3 :: bytes := by
    change Hybrid.uleb 3 ++ bytes = _
    rw [show Hybrid.uleb 3 = [3] by decide +kernel]; rfl
  change (run.values width).take 7 = xs at bits
  simpa only [wire, bits, List.append_nil] using
    Hybrid.Wire.next (by decide : 0 < 7) valid fits (.empty : Hybrid.Wire width (7 - run.size) [] [])

private theorem keyLevels :
    KeySections (key₀).page.levels (.ofList [3, 48]) (.ofList [3, 164, 42]) (.ofList kw)
      ((ks₀).flatMap rowEvents) := by
  refine ⟨by decide, by decide, by simp, by simp, ?_, ?_, by simp [keys, rowEvents], ?_⟩
  · rw [Bytes.toList_ofList]
    exact packed 1 [48] _ rfl (by decide +kernel)
  · rw [Bytes.toList_ofList]
    exact packed 2 [164, 42] _ rfl (by decide +kernel)
  · unfold Plain.encodeInt32 Plain.encodeWords
    congr 1

private theorem valueLevels (swap : Bool) :
    ListPage.V2Plain.Sections (value₀).page.levels (.ofList [3, 48]) (.ofList (defs₀ swap)) (.ofList vw)
      ((vs₀ swap).flatMap rowEvents) := by
  refine ⟨by cases swap <;> decide, by cases swap <;> decide, by simp, by simp, ?_, ?_, ?_⟩
  · rw [Bytes.toList_ofList]
    cases swap <;> exact packed 1 [48] _ rfl (by decide +kernel)
  · rw [Bytes.toList_ofList]
    cases swap
    · exact packed 2 [228, 58] _ rfl (by decide +kernel)
    · exact packed 2 [225, 58] _ rfl (by decide +kernel)
  · cases swap <;> unfold Plain.encodeInt32 Plain.encodeWords <;> congr 1

private theorem bodySlice (src : Bytes) (fr : Page.Frame) :
    (Page.Checksum.payloadBytes src fr).toList = sourceSlice src fr.payload.start fr.payload.stop := by
  simp only [Page.Checksum.payloadBytes, Footer.fileBytes, Bytes.toList, ByteArray.data_extract,
    Array.toList_extract, List.extract_eq_take_drop, sourceSlice]

public theorem witness (swap : Bool) (tail : List UInt8) :
    let src := source₀ swap tail
    ∃ ks vs, Chunk .key src key₀ ks ∧ Chunk .value src value₀ vs ∧
      rows ks = ks₀ ∧ rows vs = vs₀ swap := by
  intro src
  have inside : 90 ≤ src.length := by simp [src]
  let k : ListPage.V2Plain.Result := ⟨kf, .absent, (ks₀).flatMap rowEvents, ks₀⟩
  let v : ListPage.V2Plain.Result := ⟨vf, .absent, (vs₀ swap).flatMap rowEvents, vs₀ swap⟩
  have kh : WireFrame (key₀).framing src (key₀).span 4 kf := by
    refine ⟨by constructor <;> decide, ?_, by decide⟩
    simp only [sourceSlice, src, Bytes.toList_ofList]
    exact compact true
  have vh : WireFrame (value₀).framing src (value₀).span 53 vf := by
    refine ⟨by constructor <;> decide, ?_, by decide⟩
    simp only [sourceSlice, src, Bytes.toList_ofList]
    exact compact false
  have kb : KeyBody (key₀).page ki (Page.Checksum.payloadBytes src kf) ks₀ := by
    refine ⟨by decide, rfl, rfl, rfl, _, _, _, by simp, by simp, ?_, keyLevels⟩
    rw [bodySlice]
    simp only [sourceSlice, src, Bytes.toList_ofList]
    rfl
  have vb : ListPage.V2Plain.Body (value₀).page vi (Page.Checksum.payloadBytes src vf) (vs₀ swap) := by
    refine ⟨by decide, by cases swap <;> rfl, by cases swap <;> rfl, by cases swap <;> rfl,
      _, _, _, by simp, by simp, ?_, valueLevels swap⟩
    rw [bodySlice]
    simp only [sourceSlice, src, Bytes.toList_ofList]
    rfl
  have kframe : Frame .key src key₀ 4 k := ⟨kh, rfl, by decide, by simp [k], rfl, rfl, ki, rfl, rfl, kb⟩
  have vframe : Frame .value src value₀ 53 v := ⟨vh, rfl, by change 13 ≤ 13; decide, by simp [v],
    rfl, rfl, vi, rfl, rfl, vb⟩
  exact ⟨[k], [v], ⟨by decide, by change 53 ≤ src.length; omega, .page kframe .done, by decide⟩,
    ⟨by decide, inside, .page vframe .done, by change 1 ≤ 1; decide⟩, rfl, by cases swap <;> rfl⟩

end Silmaril.Proofs.Formats.Parquet.MapPage.V2Plain.Fixture
