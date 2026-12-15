module

public import Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Record.Defs
import Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Thms
import Silmaril.Prelude.Bytes.Thms

namespace Silmaril.Proofs.Formats.Arrow.Writer.FixedSizeBinary.Record

open Silmaril.Formats Silmaril.Formats.Arrow.Writer
open Silmaril.Formats.Arrow hiding Column
open Silmaril.Formats.Arrow.Writer.FixedSizeBinary
open Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Record

variable {cs : List Column} {n : Nat}

private theorem parts_wf (cs : List Column) : ∀ p ∈ cs.flatMap Column.parts, p.wf = true := by
  intro p mem
  obtain ⟨c, _, mem⟩ := List.mem_flatMap.mp mem
  simp only [Column.parts, pieces, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;> exact emitWords_wf _ _

private theorem extent (h : ∀ c ∈ cs, c.Shape n) :
    ((cs.flatMap Column.parts).map fun p => padded p.len).sum = bodyExtent n cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨_, len, fits⟩ := h c (by simp)
    have tail := ih (fun d hd => h d (.tail _ hd))
    rw [List.flatMap_cons, List.map_append, List.sum_append, tail]
    simp only [bodyExtent,
      List.map_cons, List.sum_cons, Column.parts, pieces, emitBitmap_length, values_length fits,
      len, List.map_nil, List.sum_nil, Nat.add_zero, bodySize, padded]

private theorem cells {c : Column} (fits : ∀ x ∈ c.slots, Fits c.field x) :
    Cells c (emitBitmap c.slots).toList (values c.field.width c.slots).toList := by
  intro i hi
  obtain ⟨bit, stride⟩ := slot_window fits i hi
  have bw : (emitBitmap c.slots).wf = true := emitWords_wf _ _
  have dw : (values c.field.width c.slots).wf = true := emitWords_wf _ _
  have bound : c.field.width * i + c.field.width ≤ (values c.field.width c.slots).len := by
    rw [values_length fits, ← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hi
  refine ⟨?_, fun v present => ?_⟩
  · simpa [Body.validAt, KBytes.get?_eq _ bw, KBytes.length_toList _ bw] using bit
  · rw [KBytes.toList_slice _ _ _ dw bound, present] at stride
    exact stride

private theorem chain {bs : List UInt8} {pos : Nat} {ds : List Buffer}
    (shape : ∀ c ∈ cs, c.Shape n) (size : pos + bodyExtent n cs = bs.length)
    (wire : PackedWire bs pos (cs.flatMap Column.parts) ds) : BodyWire bs n pos cs ds := by
  induction cs generalizing pos ds with
  | nil =>
    cases ds with
    | nil => simp [bodyExtent] at size; subst pos; exact .nil
    | cons => contradiction
  | cons c cs ih =>
    have h := shape c (by simp)
    have v := emitBitmap_length c.slots
    have d := values_length h.2.2
    rw [h.2.1] at v d
    simp only [List.flatMap_cons, Column.parts, pieces, List.cons_append, List.nil_append] at wire
    cases ds with
    | nil => contradiction
    | cons x ds =>
      cases ds with
      | nil => exact False.elim wire.2.2
      | cons y ds =>
        simp only [PackedWire, v, d, Nat.add_assoc] at wire
        obtain ⟨rfl, bits, rfl, data, more⟩ := wire
        refine .cons pos ((n + 7) / 8) c h (.inr rfl) ?_ ?_
        · unfold octets padded
          rw [bits, data]
          exact cells h.2.2
        · apply ih (fun d hd => shape d (.tail _ hd))
          · simpa only [bodyExtent, List.map_cons, List.sum_cons, bodySize, padded, Nat.add_assoc] using size
          · simpa only [padded, Nat.add_assoc] using more

public theorem packed_record (shape : ∀ c ∈ cs, c.Shape n) :
    let (ds, body) := pack cs
    body.wf = true ∧ body.len = bodyExtent n cs ∧ BodyWire body.toList n 0 cs ds ∧
      PackedWire body.toList 0 (cs.flatMap Column.parts) ds := by
  have wf := packBuffers_wf 0 _ (parts_wf cs)
  have len := (packBuffers_length 0 _).trans (extent shape)
  have wire := packBuffers_exact _ (parts_wf cs)
  exact ⟨wf, len, chain shape (by simp [KBytes.length_toList _ wf, len]) wire, wire⟩

end Silmaril.Proofs.Formats.Arrow.Writer.FixedSizeBinary.Record
