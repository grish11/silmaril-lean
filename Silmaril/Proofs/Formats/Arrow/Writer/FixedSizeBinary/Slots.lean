module

public import Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Defs
import Silmaril.Formats.Arrow.Writer.Thms
import Silmaril.Prelude.Bytes.Equiv.Thms

namespace Silmaril.Proofs.Formats.Arrow.Writer.FixedSizeBinary

open Silmaril.Formats Silmaril.Formats.Arrow Silmaril.Formats.Arrow.Writer
open Silmaril.Formats.Arrow.Writer.FixedSizeBinary
open Silmaril.Formats.Arrow.MetadataWriter.FixedSizeBinarySchema (Declaration WidthOK)

variable {field : Declaration} {xs : List Slot}

private theorem length_physical {x : Slot} (h : Fits field x) :
    (physical field.width x).length = field.width := by
  cases x with
  | none => simp [physical]
  | some v => simpa [physical, Fits] using h

private theorem flat_length (h : ∀ x ∈ xs, Fits field x) :
    (xs.flatMap (physical field.width)).length = field.width * xs.length := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ,
      length_physical (h x (by simp)), ih (fun y mem => h y (.tail _ mem)), Nat.add_comm]

private theorem at_stride (h : ∀ x ∈ xs, Fits field x) (i : Nat) (hi : i < xs.length) :
    ((xs.flatMap (physical field.width)).drop (field.width * i)).take field.width =
      physical field.width xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x tail ih =>
    have len := length_physical (h x (by simp))
    cases i with
    | zero => simp [len]
    | succ i =>
      rw [List.flatMap_cons, Nat.mul_succ, List.drop_append, len, Nat.add_sub_cancel]
      rw [List.drop_eq_nil_of_le (by omega), List.nil_append]
      exact ih (fun y mem => h y (.tail _ mem)) i (by simpa using hi)

public theorem values_length (h : ∀ x ∈ xs, Fits field x) :
    (values field.width xs).len = field.width * xs.length := by
  simp only [values, emitWords_length, List.length_map, Nat.one_mul, flat_length h]

public theorem slot_window (h : ∀ x ∈ xs, Fits field x) (i : Nat) (hi : i < xs.length) :
    Body.validAt (emitBitmap xs) i = some xs[i].isSome ∧
      ((values field.width xs).slice (field.width * i) field.width).toList = physical field.width xs[i] := by
  refine ⟨emitBitmap_valid xs i hi, ?_⟩
  have fits : field.width * i + field.width ≤ (values field.width xs).len := by
    rw [values_length h, ← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hi
  rw [KBytes.toList_slice (values field.width xs) _ _ (emitWords_wf _ _) fits, values, emitBytes_bytes]
  exact at_stride h i hi

public theorem read_slot (width : WidthOK field.width) (h : ∀ x ∈ xs, Fits field x)
    (i : Nat) (hi : i < xs.length) :
    readSlot field (emitBitmap xs) (values field.width xs) i = some xs[i] := by
  obtain ⟨bit, window⟩ := slot_window h i hi
  have fits : field.width * i + field.width ≤ (values field.width xs).len := by
    rw [values_length h, ← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hi
  have shape := h _ (List.getElem_mem hi)
  have valid : (emitBitmap xs).wf = true := emitWords_wf _ _
  have data : (values field.width xs).wf = true := emitWords_wf _ _
  simp only [readSlot, valid, data, Nat.not_lt.mpr fits, Bool.not_true, Bool.false_eq_true,
    or_self, bit, window]
  cases x : xs[i] with
  | none => simp [Fits, x] at shape; simp [shape]; exact width
  | some v => simp [physical]; exact width

public theorem read_slot_of_windows (width : WidthOK field.width) (h : ∀ x ∈ xs, Fits field x)
    {bitmap data : KBytes} (bw : bitmap.wf = true) (dw : data.wf = true)
    (bits : bitmap.toList = (emitBitmap xs).toList)
    (bytes : data.toList = (values field.width xs).toList) (i : Nat) (hi : i < xs.length) :
    readSlot field bitmap data i = some xs[i] := by
  have valid : (emitBitmap xs).wf = true := emitWords_wf _ _
  have val : (values field.width xs).wf = true := emitWords_wf _ _
  have bit : Body.validAt bitmap i = Body.validAt (emitBitmap xs) i := by
    unfold Body.validAt
    rw [KBytes.len_eq_of_equiv bw valid bits, KBytes.get?_congr bw valid bits]
  have size := KBytes.len_eq_of_equiv dw val bytes
  have fits : field.width * i + field.width ≤ data.len := by
    rw [size, values_length h, ← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hi
  have same := KBytes.equiv_iff.mp (KBytes.slice_congr dw val bytes fits)
  rw [← read_slot width h i hi]
  simp only [readSlot, bw, dw, valid, val, size, bit, same]

public theorem masked (width : WidthOK field.width) (nullable : field.nullable = true)
    {bitmap data : KBytes} {i : Nat} (bw : bitmap.wf = true) (dw : data.wf = true)
    (bit : Body.validAt bitmap i = some false) (fits : field.width * i + field.width ≤ data.len) :
    readSlot field bitmap data i = some none := by
  simp [readSlot, bw, dw, bit, nullable, Nat.not_lt.mpr fits]
  exact width

public theorem packed (h : ∀ x ∈ xs, Fits field x) :
    let ps := pieces field.width xs
    let ds := (packBuffers 0 ps).1
    let body := (packBuffers 0 ps).2
    let n := (xs.length + 7) / 8
    ds = [⟨0, n⟩, ⟨n + padding n, field.width * xs.length⟩] ∧
      PackedWire body.toList 0 ps ds ∧ body.wf = true ∧
      body.len = bodySize field.width xs.length ∧ body.len % 8 = 0 := by
  let ps := pieces field.width xs
  have wf : ∀ p ∈ ps, p.wf = true := by
    intro p mem
    simp only [ps, pieces, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> exact emitWords_wf _ _
  refine ⟨?_, packBuffers_exact ps wf, packBuffers_wf 0 ps wf, ?_, packBuffers_aligned 0 ps⟩
  · simp [pieces, packBuffers, emitBitmap_length, values_length h]
  · rw [packBuffers_length]
    simp [pieces, bodySize, emitBitmap_length, values_length h]

end Silmaril.Proofs.Formats.Arrow.Writer.FixedSizeBinary
