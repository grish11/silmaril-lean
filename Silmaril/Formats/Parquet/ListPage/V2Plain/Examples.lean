module

public import Silmaril.Formats.Parquet.ListPage.V2Plain.Thms
import Silmaril.Proofs.Formats.Parquet.ListPage.V2Plain.Fixture

/-! Unchanged page at [4,45) of a PyArrow 26.0.1 file with a nullable
`xs: list<element: int32>`. The tail can contain the original footer. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.ListPage.V2Plain.Examples

def rows : List Row :=
  [none, some [], some [none], some [some Int32.minValue, none, some Int32.maxValue], some [some 0]]

def info : Page.DataV2 := ⟨7, 4, 5, 0, 3, 2, false⟩
def frame : Page.Frame := ⟨⟨17, 17, none, .dataV2 info⟩, ⟨4, 28⟩, ⟨28, 45⟩⟩
def framing : Page.Limits := ⟨24, 1, {}⟩
def limits : ListPage.Limits := ⟨17, 5, ⟨7, 3⟩⟩

def source (tail : List UInt8) : Bytes := .ofList
  ([80, 65, 82, 49, 21, 6, 21, 34, 21, 34, 92, 21, 14, 21, 8, 21, 10, 21, 0, 21, 6, 21, 4, 18, 28, 0, 0, 0,
    3, 48, 3, 228, 62, 0, 0, 0, 128, 255, 255, 255, 127, 0, 0, 0, 0] ++ tail)

theorem witness (tail : List UInt8) :
    45 ≤ (source tail).length ∧ Page.HeaderWire.WireFrame framing (source tail) ⟨4, 45⟩ 4 frame ∧
      Body limits info (Page.Checksum.payloadBytes (source tail) frame) rows :=
  Silmaril.Proofs.Formats.Parquet.ListPage.V2Plain.Fixture.witness tail

theorem original (tail : List UInt8) :
    read framing limits 0 (source tail) ⟨4, 45⟩ 4 =
      .ok ⟨frame, .absent, [.nullList, .emptyList, .first none, .first (some Int32.minValue),
        .next none, .next (some Int32.maxValue), .first (some 0)], rows⟩ := by
  obtain ⟨inside, wire, body⟩ := witness tail
  exact (read_page inside wire rfl rfl rfl (by decide) (by simp [frame]) body).1

/-- Synthetic budget. The complete stored body needs 17 bytes. -/
theorem short_body (tail : List UInt8) :
    read framing { limits with maxBodyBytes := 16 } 0 (source tail) ⟨4, 45⟩ 4 =
      .error (.checksum .byteLimit) := by
  obtain ⟨inside, wire, _⟩ := witness tail
  rw [read_eq (i := info) inside wire rfl rfl rfl]
  rfl

/-- Synthetic body with too few bytes for even the two level sections. -/
theorem short_levels : decode limits info (.ofList [3, 48, 3, 228]) = .error (.page .bodySize) := by
  simp [decode, info, limits]
  rfl

/-- Synthetic count edits at the assembly boundary, with all original slots. -/
theorem wrong_rows : assemble { info with numRows := 4 } (rows.flatMap rowEvents) =
    .error (.page (.rowCount 4 5)) := by
  rw [assemble, reconstruct_iff.mpr rfl]
  rfl

theorem wrong_nulls : assemble { info with numNulls := 3 } (rows.flatMap rowEvents) = .error .nullCount := by
  rw [assemble, reconstruct_iff.mpr rfl]
  rfl

/-- A synthetic RLE body starts with a continuation of a null element. -/
theorem continuation :
    decode limits ⟨1, 1, 0, 0, 2, 2, false⟩ (.ofList [2, 1, 2, 2]) =
      .error (.page .continuationWithoutList) :=
  Silmaril.Proofs.Formats.Parquet.ListPage.V2Plain.Fixture.continuation

end Silmaril.Formats.Parquet.ListPage.V2Plain.Examples
