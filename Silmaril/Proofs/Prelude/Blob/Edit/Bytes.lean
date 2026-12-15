module

public import Silmaril.Prelude.Blob.Edit.Defs
import Init.Data.ByteArray.Lemmas

public section
namespace Silmaril.Proofs.Blob.Edit

open Silmaril.Blob

theorem get_resizeBytes (a : ByteArray) (n i : Nat) (h : i < (resizeBytes a n).size) :
    (resizeBytes a n)[i] = if hi : i < a.size then a[i] else 0 := by
  have hn : i < n := by simpa using h
  unfold resizeBytes at h ⊢
  split
  · rw [ByteArray.getElem_append_left (by simp; omega)]
    simp [truncateBytes_eq_extract, ByteArray.getElem_extract]
  · rw [ByteArray.getElem_append_right (by simp; omega)]
    simp [zeros, ByteArray.getElem_eq_getElem_data]

theorem resizeBytes_resizeBytes (a : ByteArray) (m n : Nat) (h : min n a.size ≤ m) :
    resizeBytes (resizeBytes a m) n = resizeBytes a n := by
  apply ByteArray.ext_getElem (by simp)
  intro i hi hi'
  have hn : i < n := by simpa using hi
  simp only [get_resizeBytes, size_resizeBytes]
  split <;> split <;> first | rfl | omega

theorem nonoverlap_iff (s : Span) (i : Nat) :
    Nonoverlap s i ↔ ¬ ∃ j, s.start ≤ j ∧ j < s.stop ∧ i ≤ j ∧ j < i + s.length := by
  unfold Nonoverlap Span.stop
  constructor
  · rintro h ⟨j, hj⟩
    omega
  · intro h
    apply Decidable.byContradiction
    intro k
    exact h ⟨max s.start i, by omega⟩

variable (a : ByteArray) (s : Span) (b : ByteArray) (i : Nat)
variable (ha : s.Fits a.size) (hb : i + s.length ≤ b.size)

theorem snapshot :
    copyBytes a s b i ha hb =
      b.extract 0 i ++ sliceBytes a s ha ++ b.extract (i + s.length) b.size := by
  have h : s.length ≤ a.size - s.start := by
    simp only [Span.Fits, Span.stop] at ha
    omega
  simp only [copyBytes, ByteArray.copySlice_eq_append, ByteArray.size_data,
    Nat.min_eq_left h, sliceBytes, Span.stop]

theorem copied :
    segment? ⟨i, s.length⟩ (copyBytes a s b i ha hb) = some (sliceBytes a s ha) := by
  have hi : (b.extract 0 i).size = i := by simp; omega
  simp only [segment?, Span.Fits, Span.stop, size_copyBytes, hb, ↓reduceIte]
  rw [snapshot, ByteArray.extract_append, ByteArray.extract_append_eq_right hi.symm (by simp [hi])]
  simp [hi]

theorem unchanged (j : Nat) (hj : j < b.size) (outside : j < i ∨ i + s.length ≤ j) :
    (copyBytes a s b i ha hb)[j]'(by simpa) = b[j] := by
  have hi : (b.extract 0 i).size = i := by simp; omega
  simp only [snapshot]
  rcases outside with before | after
  · rw [ByteArray.getElem_append_left (by simp [hi]; omega),
        ByteArray.getElem_append_left (by simp [hi, before]), ByteArray.getElem_extract]
    simp
  · rw [ByteArray.getElem_append_right (by simp [hi, after]), ByteArray.getElem_extract]
    simp [hi, Nat.add_sub_of_le after]

theorem copyBytes_zero (h : s.length = 0) : copyBytes a s b i ha hb = b := by
  apply ByteArray.ext_getElem (by simp)
  intro j _ hj
  exact unchanged a s b i ha hb j hj (by omega)

end Silmaril.Proofs.Blob.Edit
