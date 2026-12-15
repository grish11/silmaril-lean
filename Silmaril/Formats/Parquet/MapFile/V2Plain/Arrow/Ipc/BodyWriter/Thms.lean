module

public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.BodyWriter.Defs
public import Silmaril.Formats.Feather.V2.MapInt32.Thms
import Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.BodyWriter.Packing
import Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.BodyWriter.Slots
import Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.BodyWriter.Rows

/-! Numeric admission gives independent physical payload evidence on
any well-formed carrier with the emitted body octets. -/

public section

namespace Silmaril.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.BodyWriter

open Feather.V2.MapInt32
open Arrow.Body (sliceBuffer validAt)
open Arrow.Writer (PackedWire padding)

variable {rs : List Row} {s : KBytes} {l : Limits} {n m i : Nat}

theorem extent : (body rs).wf = true ∧ (body rs).len % 8 = 0 ∧
    (body rs).len = size rs.length (entries rs).length :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.BodyWriter.extent

theorem packing :
    PackedWire (body rs).toList 0 (pieces rs) (layout rs).buffers ∧
    (body rs).toList = (pieces rs).flatMap (fun p => p.toList ++ (KBytes.zeros (padding p.len)).toList) :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.BodyWriter.packing

theorem check_iff : check l n m = .ok () ↔ Fits l n m :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.BodyWriter.check_iff

theorem emit_iff {result : Layout × KBytes} :
    emit l rs = .ok result ↔ Fits l rs.length (entries rs).length ∧ result = (layout rs, body rs) :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.BodyWriter.emit_iff

theorem widths (ok : Fits l rs.length (entries rs).length) :
    (∀ node ∈ (record (layout rs)).nodes, node.nullCount ≤ node.length ∧ node.length < 2^63) ∧
    (∀ d ∈ (layout rs).buffers, d.offset + d.length < 2^63) :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.BodyWriter.widths ok

theorem segment (hi : i < rs.length) :
    endpoint rs (i + 1) = endpoint rs i + (rs[i].getD []).length ∧
    (entries rs).extract (endpoint rs i) (endpoint rs (i + 1)) = rs[i].getD [] :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.BodyWriter.segment hi

theorem offset (wf : s.wf = true) (bytes : s.toList = (body rs).toList) (small : (entries rs).length < 2^31)
    (hi : i ≤ rs.length) :
    (sliceBuffer s (layout rs).offsets).readLE (4 * i) 4 = some (endpoint rs i) ∧ endpoint rs i < 2^31 :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.BodyWriter.offset ⟨wf, extent.1, bytes⟩ small hi

theorem parent_bit (wf : s.wf = true) (bytes : s.toList = (body rs).toList) (hi : i < rs.length) :
    validAt (sliceBuffer s (layout rs).parentBits) i = some rs[i].isSome :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.BodyWriter.parent_bit ⟨wf, extent.1, bytes⟩ hi

theorem words (wf : s.wf = true) (bytes : s.toList = (body rs).toList) (hi : i < (entries rs).length) :
    let x := (entries rs)[i]
    let l := layout rs
    validAt (sliceBuffer s l.entryBits) i = some true ∧ validAt (sliceBuffer s l.keyBits) i = some true ∧
    (sliceBuffer s l.keyData).readLE (4 * i) 4 = some (keyWord x) ∧
    validAt (sliceBuffer s l.valueBits) i = some x.2.isSome ∧
    (sliceBuffer s l.valueData).readLE (4 * i) 4 = some (valueWord x) :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.BodyWriter.words ⟨wf, extent.1, bytes⟩ hi

theorem rows (small : (entries rs).length < 2^31) (wf : s.wf = true)
    (bytes : s.toList = (body rs).toList) : RowsAt (layout rs) s rs :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.BodyWriter.rows small wf bytes

/-- The stored entry count is exactly the sum over visible windows. -/
theorem counts (rs : List Row) :
    (layout rs).parent.length = rs.length ∧
      (layout rs).entries.length = (rs.map fun r => (r.getD []).length).sum :=
  ⟨rfl, List.length_flatMap⟩

theorem repeated (hi : i < rs.length) (empty : rs[i] = none ∨ rs[i] = some []) :
    endpoint rs (i + 1) = endpoint rs i := by
  rw [(segment hi).1]
  rcases empty with h | h <;> simp [h]

/-- No uniqueness test at the physical layer. -/
theorem admitted (ok : Fits l rs.length (entries rs).length) :
    emit l rs = .ok (layout rs, body rs) ∧ RowsAt (layout rs) (body rs) rs ∧
      readRows (layout rs) (body rs) = .ok rs := by
  have h := rows ok.2.1 extent.1 rfl
  exact ⟨emit_iff.mpr ⟨ok, rfl⟩, h, rows_iff.mpr h⟩

end Silmaril.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.BodyWriter
