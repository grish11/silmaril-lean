module

public import Silmaril.Formats.Parquet.ListPage.V2Plain.Thms
import Silmaril.Formats.ThriftCompact.Wire.Thms

namespace Silmaril.Proofs.Formats.Parquet.ListPage.V2Plain.Fixture

open Silmaril.Formats Silmaril.Formats.Parquet
open ListPage ListPage.V2Plain Page.HeaderWire ThriftCompact.Wire

local notation "info₀" => (Page.DataV2.mk 7 4 5 0 3 2 false)
local notation "frame₀" => (Page.Frame.mk (Page.Header.mk 17 17 none (Page.Kind.dataV2 info₀)) (Footer.Span.mk 4 28) (Footer.Span.mk 28 45))
local notation "limits₀" => (ListPage.Limits.mk 17 5 (Hybrid.Limits.mk 7 3))
local notation "rows₀" => ([none, some [], some [none],
  some [some Int32.minValue, none, some Int32.maxValue], some [some 0]] : List Row)
local notation "header₀" =>
  ([21, 6, 21, 34, 21, 34, 92, 21, 14, 21, 8, 21, 10, 21, 0, 21, 6, 21, 4, 18, 28, 0, 0, 0] : List UInt8)
local notation "words₀" => ([0, 0, 0, 128, 255, 255, 255, 127, 0, 0, 0, 0] : List UInt8)
local notation "body₀" => ([3, 48, 3, 228, 62] ++ words₀)

private theorem compact : HeaderV2Wire {} header₀ (frame₀).value := by
  let inner : List (Int × Value) :=
    [(1, .int .i32 7), (2, .int .i32 4), (3, .int .i32 5), (4, .int .i32 0),
      (5, .int .i32 3), (6, .int .i32 2), (7, .bool false), (8, .struct [])]
  refine ⟨[(1, .int .i32 3), (2, .int .i32 17), (3, .int .i32 17), (8, .struct inner)], ?_, ?_, ?_⟩
  · exact FieldsWire.i32 0x15 6 1 (by decide) <|
      FieldsWire.i32 0x15 34 1 (by decide) <|
      FieldsWire.i32 0x15 34 1 (by decide) <|
      FieldsWire.struct (rest := [0]) 0x5c 5 (by decide)
        (FieldsWire.i32 0x15 14 1 (by decide) <|
         FieldsWire.i32 0x15 8 1 (by decide) <|
         FieldsWire.i32 0x15 10 1 (by decide) <|
         FieldsWire.i32 0x15 0 1 (by decide) <|
         FieldsWire.i32 0x15 6 1 (by decide) <|
         FieldsWire.i32 0x15 4 1 (by decide) <|
         FieldsWire.bool 0x12 1 false (by decide) <|
         FieldsWire.struct (payload := [0]) (rest := [0]) 0x1c 1 (by decide)
           (.stop 0) (.stop 8)) (.stop 8)
  · simp [Fits, Value.Fits, FieldsFit, inner]
  · refine ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, inner, _, rfl, rfl, ?_⟩
    exact ⟨rfl, rfl, rfl, by decide, rfl, rfl, rfl, .inr rfl, by decide⟩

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

private theorem levels :
    Sections (limits₀).levels (.ofList [3, 48]) (.ofList [3, 228, 62])
      (.ofList words₀) ((rows₀).flatMap rowEvents) := by
  refine ⟨by decide, by decide, by simp, by simp, ?_, ?_, ?_⟩
  · rw [Bytes.toList_ofList]
    exact packed 1 [48] _ rfl (by decide +kernel)
  · rw [Bytes.toList_ofList]
    exact packed 2 [228, 62] _ rfl (by decide +kernel)
  · unfold Plain.encodeInt32 Plain.encodeWords
    congr 1

public theorem witness (tail : List UInt8) :
    let src := Bytes.ofList ([80, 65, 82, 49] ++ header₀ ++ body₀ ++ tail)
    45 ≤ src.length ∧ WireFrame ⟨24, 1, {}⟩ src ⟨4, 45⟩ 4 frame₀ ∧
      Body limits₀ info₀ (Page.Checksum.payloadBytes src frame₀) rows₀ := by
  intro src
  refine ⟨?_, ⟨?_, ?_, by decide⟩, by decide, rfl, rfl, rfl, _, _, _, by simp, by simp, ?_, levels⟩
  · simp [src]
  · constructor <;> decide
  · simp only [sourceSlice, src, Bytes.toList_ofList]
    exact compact
  · simp only [Page.Checksum.payloadBytes, Footer.fileBytes, Bytes.toList, ByteArray.data_extract,
      Array.toList_extract, List.extract_eq_take_drop]
    change sourceSlice src 28 45 = _
    simp only [sourceSlice, src, Bytes.toList_ofList]
    rfl

private theorem single (width value : Nat) (bytes : List UInt8)
    (fit : value < 2 ^ width) (octets : (Hybrid.Run.repeated 1 value).wire width = bytes) :
    Hybrid.Wire width 1 bytes [value] := by
  let run := Hybrid.Run.repeated 1 value
  have valid : run.Valid width := by simp [Hybrid.Run.Valid, run, Hybrid.Run.size, Hybrid.runLimit, fit]
  have count : run.Fits 1 := by simp [Hybrid.Run.Fits, run]
  change run.wire width = bytes at octets
  have items : (run.values width).take 1 = [value] := rfl
  simpa only [octets, items, List.append_nil] using
    Hybrid.Wire.next (by decide : 0 < 1) valid count (.empty : Hybrid.Wire width (1 - run.size) [] [])

/-- Two valid one-slot RLE runs with repetition one and definition two. -/
public theorem continuation :
    decode limits₀ ⟨1, 1, 0, 0, 2, 2, false⟩ (.ofList [2, 1, 2, 2]) =
      .error (.page .continuationWithoutList) := by
  have levels : Sections (limits₀).levels (.ofList [2, 1]) (.ofList [2, 2])
      (.ofList []) [.next none] := by
    refine ⟨by decide, by decide, by simp, by simp, ?_, ?_, rfl⟩
    · rw [Bytes.toList_ofList]
      exact single 1 1 [2, 1] (by decide) (by decide +kernel)
    · rw [Bytes.toList_ofList]
      exact single 2 2 [2, 2] (by decide) (by decide +kernel)
  rw [decode_eq (l := limits₀) (i := ⟨1, 1, 0, 0, 2, 2, false⟩)
    (body := .ofList [2, 1, 2, 2]) (by decide) rfl (by simp) (by simp) (by simp) levels, leading_next]
  rfl

end Silmaril.Proofs.Formats.Parquet.ListPage.V2Plain.Fixture
