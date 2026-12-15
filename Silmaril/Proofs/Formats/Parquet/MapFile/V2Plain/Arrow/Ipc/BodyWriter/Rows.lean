module

public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.BodyWriter.Defs
public import Silmaril.Formats.Feather.V2.MapInt32.Defs
import Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.BodyWriter.Slots
import Silmaril.Prelude.Bytes.Thms

namespace Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.BodyWriter

open Silmaril.Formats Parquet.MapFile.V2Plain.ToArrow.Ipc.BodyWriter Feather.V2.MapInt32
open Arrow.Body (sliceBuffer)

variable {rs : List Row} {s : KBytes} {l : Limits} {n m : Nat}

public theorem check_iff : check l n m = .ok () ↔ Fits l n m := by
  unfold check Fits
  grind

public theorem emit_iff {result : Layout × KBytes} :
    emit l rs = .ok result ↔ Fits l rs.length (entries rs).length ∧ result = (layout rs, body rs) := by
  rw [← check_iff]
  unfold emit
  cases check l rs.length (entries rs).length <;> simp [bind, Except.bind, pure, Except.pure, eq_comm]

private theorem fits (h : Same s (body rs)) (small : (entries rs).length < 2^31) :
    (layout rs).Fits s := by
  have at_ (i : Nat) (hi : i ≤ rs.length) :
      Arrow.Body.offsetAt (sliceBuffer s (layout rs).offsets) i = some (endpoint rs i) := by
    obtain ⟨word, narrow⟩ := offset h small hi
    simp [Arrow.Body.offsetAt, word, narrow]
  refine ⟨(regions h).1, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    at_ 0 (by omega), ?_⟩
  · right
    simp only [sliceBuffer, KBytes.len_slice, layout, bitmapSize]
    omega
  · left
    exact KBytes.len_slice _ _ _
  · left
    exact KBytes.len_slice _ _ _
  · simp only [Layout.keys, Arrow.Body.PayloadExtent, sliceBuffer, KBytes.len_slice, layout, Nat.le_refl]
  · right
    simp only [Layout.values, Arrow.Body.ColumnBuffers.validity, sliceBuffer, KBytes.len_slice, layout, bitmapSize]
    omega
  · simp only [Layout.values, Arrow.Body.PayloadExtent, sliceBuffer, KBytes.len_slice, layout, Nat.le_refl]
  · exact KBytes.len_slice _ _ _
  · change Arrow.Body.offsetAt _ rs.length = some (entries rs).length
    simpa [endpoint] using at_ rs.length (by omega)

private theorem indexed {α : Type} {xs : List α} {P : Nat → α → Prop}
    (each : ∀ i (hi : i < xs.length), P i xs[i]) : List.Forall₂ P (List.range xs.length) xs := by
  refine List.forall₂_iff_get.mpr ⟨by simp, fun i _ hi => ?_⟩
  simpa using each i hi

public theorem rows (small : (entries rs).length < 2^31) (wf : s.wf = true)
    (bytes : s.toList = (body rs).toList) : RowsAt (layout rs) s rs := by
  have h : Same s (body rs) := ⟨wf, extent.1, bytes⟩
  exact ⟨fits h small, rfl, entries rs, rfl, indexed (fun _ hi => entry h hi),
    indexed (fun _ hi => parent h small hi)⟩

private theorem inside {len prev : Nat} {ds : List Arrow.Buffer} (fit : Arrow.BuffersFit len prev ds)
    (d : Arrow.Buffer) (mem : d ∈ ds) : d.offset + d.length ≤ len := by
  induction ds generalizing prev with
  | nil => simp at mem
  | cons a ds ih =>
    rcases List.mem_cons.mp mem with rfl | more
    · exact fit.1.2.2
    · exact ih fit.2 more

public theorem widths (ok : Fits l rs.length (entries rs).length) :
    (∀ node ∈ (record (layout rs)).nodes, node.nullCount ≤ node.length ∧ node.length < 2^63) ∧
    (∀ d ∈ (layout rs).buffers, d.offset + d.length < 2^63) := by
  constructor
  · have a := ok.1
    have b : (entries rs).length < 2^63 := by have := ok.2.1; omega
    simp [record, layout, a, b, List.countP_le_length]
  · intro d mem
    have fit := (regions (rs := rs) ⟨extent.1, extent.1, rfl⟩).1
    exact Nat.lt_of_le_of_lt (inside fit d mem) (extent.2.2.trans_lt ok.2.2.1)

end Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.BodyWriter
