module

public import Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Record.Defs
import Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Thms
import Silmaril.Prelude.Bytes.Thms

namespace Silmaril.Proofs.Formats.Arrow.Writer.FixedSizeBinary.Record

open Silmaril.Formats Silmaril.Formats.Arrow.Writer
open Silmaril.Formats.Arrow hiding Column
open Silmaril.Formats.Arrow.Writer.FixedSizeBinary
open Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Record

variable {bs : List UInt8} {n pos : Nat} {cs : List Column} {ds : List Buffer}

public theorem geometry (wire : BodyWire bs n pos cs ds) (aligned : pos % 8 = 0) :
    pos ≤ bs.length ∧ bs.length % 8 = 0 ∧ ds.length = 2 * cs.length ∧
      (∀ c ∈ cs, c.Shape n) ∧ (∀ d ∈ ds, d.offset % 8 = 0 ∧ d.offset + d.length ≤ bs.length) := by
  induction wire with
  | nil => simp [aligned]
  | cons off k c h _ _ _ ih =>
    have ak : padded k % 8 = 0 := padding_aligned k
    have av : padded (c.field.width * n) % 8 = 0 := padding_aligned _
    obtain ⟨inside, last, count, shapes, bounds⟩ := ih (by omega)
    refine ⟨by omega, last, by simp [count]; omega, ?_, ?_⟩
    · simpa using And.intro h shapes
    · intro d mem
      rcases List.mem_cons.mp mem with rfl | mem
      · dsimp; unfold padded at inside; omega
      rcases List.mem_cons.mp mem with rfl | mem
      · dsimp; unfold padded at *; omega
      · exact bounds d mem

public theorem ordinal (w : BodyWire bs n pos cs ds) {i : Nat} {c : Column}
    (atColumn : cs[i]? = some c) :
    (cs.map Column.field)[i]? = some c.field ∧
    (cs.map Column.node)[i]? = some ⟨n, c.slots.countP Option.isNone⟩ ∧
    ∃ off k, (k = 0 ∨ k = (n + 7) / 8) ∧
      ds[2 * i]? = some ⟨off, k⟩ ∧ ds[2 * i + 1]? = some ⟨off + padded k, c.field.width * n⟩ ∧
      Cells c (octets bs off k) (octets bs (off + padded k) (c.field.width * n)) := by
  induction w generalizing i with
  | nil => simp at atColumn
  | cons off k d h bm raw _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at atColumn
      subst d
      exact ⟨rfl, by simp [Column.node, h.2.1], off, k, bm, rfl, rfl, raw⟩
    | succ i =>
      simpa only [List.map_cons, Nat.mul_succ, List.getElem?_cons_succ] using ih atColumn

private theorem gather (f : Nat → Option Slot) (xs : List Slot)
    (read : ∀ i (h : i < xs.length), f i = some xs[i]) :
    (List.range xs.length).mapM f = some xs := by
  have go (is : List Nat) (ok : ∀ i ∈ is, i < xs.length) :
      is.mapM f = some (is.map fun i => xs[i]?.getD none) := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      have hi := ok i (by simp)
      simp [List.mapM_cons, read i hi, ih (fun j hj => ok j (.tail _ hj)), hi]
  rw [go _ (by simp)]
  congr 1
  exact List.ext_getElem (by simp) (by intro i hi hj; simp [hj])

private theorem raw_slot {c : Column} (h : c.Shape n) {bitmap data : KBytes}
    (bw : bitmap.wf = true) (dw : data.wf = true) (size : data.len = c.field.width * n)
    (raw : Cells c bitmap.toList data.toList) (i : Nat) (hi : i < c.slots.length) :
    readSlot c.field bitmap data i = some c.slots[i] := by
  obtain ⟨mask, stride⟩ := raw i hi
  have bit : Body.validAt bitmap i = some c.slots[i].isSome := by
    simpa [Body.validAt, KBytes.length_toList _ bw, KBytes.get?_eq _ bw] using mask
  have bound : c.field.width * i + c.field.width ≤ data.len := by
    rw [size, ← Nat.mul_succ, ← h.2.1]
    exact Nat.mul_le_mul_left _ hi
  cases slot : c.slots[i] with
  | none =>
    have nullable := h.2.2 _ (List.getElem_mem hi)
    rw [slot] at nullable bit
    exact masked h.1 nullable bw dw bit bound
  | some v =>
    have bytes : (data.slice (c.field.width * i) c.field.width).toList = v.toList :=
      (KBytes.toList_slice _ _ _ dw bound).trans (stride v slot)
    rw [slot] at bit
    simp [readSlot, bw, dw, Nat.not_lt.mpr bound, bit, bytes]
    exact h.1

public theorem read_columns {body : KBytes} (wf : body.wf = true)
    (wire : BodyWire body.toList n pos cs ds) (aligned : pos % 8 = 0) :
    readColumns body n pos (cs.map Column.field) (cs.map Column.node) ds = some cs := by
  have len := KBytes.length_toList _ wf
  induction wire with
  | nil => simp [readColumns, len]
  | cons off k c h bm raw tail ih =>
    have ak : padded k % 8 = 0 := padding_aligned k
    have av : padded (c.field.width * n) % 8 = 0 := padding_aligned _
    have next : (off + padded k + padded (c.field.width * n)) % 8 = 0 := by omega
    have bound := len ▸ (geometry tail next).1
    have bk : off + k ≤ body.len := by unfold padded at bound; omega
    have bv : off + padded k + c.field.width * n ≤ body.len := by unfold padded at *; omega
    have oct : Cells c (body.slice off k).toList
        (body.slice (off + padded k) (c.field.width * n)).toList := by
      rw [KBytes.toList_slice _ _ _ wf bk, KBytes.toList_slice _ _ _ wf bv]
      exact raw
    have slots := gather _ c.slots (raw_slot h (KBytes.wf_slice _ _ _ wf bk)
      (KBytes.wf_slice _ _ _ wf bv) (KBytes.len_slice _ _ _) oct)
    rw [h.2.1] at slots
    have mask : ¬ (k ≠ 0 ∧ k ≠ (n + 7) / 8) := by omega
    simp [readColumns, Column.node, h.2.1, mask, Nat.not_lt.mpr bound, slots, ih next]
    exact h.1

end Silmaril.Proofs.Formats.Arrow.Writer.FixedSizeBinary.Record
