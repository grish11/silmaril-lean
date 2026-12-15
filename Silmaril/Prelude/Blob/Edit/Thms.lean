module

public import Silmaril.Prelude.Blob.Edit.Defs
import Silmaril.Proofs.Prelude.Blob.Edit.Bytes
import Init.Data.ByteArray.Lemmas

/-! # Contents, bounds and read-back laws for byte edits -/

public section
namespace Silmaril.Blob

theorem truncateBytes_of_le (a : ByteArray) {n : Nat} (h : a.size ≤ n) :
    truncateBytes a n = a := by
  simp [truncateBytes, Nat.not_lt.mpr h]

theorem truncateBytes_truncateBytes (a : ByteArray) (m n : Nat) :
    truncateBytes (truncateBytes a m) n = truncateBytes a (min n m) := by
  simp [truncateBytes_eq_extract, ByteArray.extract_extract]

theorem resizeBytes_of_le (a : ByteArray) {n : Nat} (h : n ≤ a.size) :
    resizeBytes a n = truncateBytes a n := by
  rw [resizeBytes, Nat.sub_eq_zero_of_le h, show zeros 0 = ByteArray.empty from rfl,
    ByteArray.append_empty]

@[simp] theorem resizeBytes_size (a : ByteArray) : resizeBytes a a.size = a :=
  (resizeBytes_of_le a (Nat.le_refl _)).trans (truncateBytes_of_le a (Nat.le_refl _))

theorem get_resizeBytes (a : ByteArray) (n i : Nat) (h : i < (resizeBytes a n).size) :
    (resizeBytes a n)[i] = if hi : i < a.size then a[i] else 0 :=
  Proofs.Blob.Edit.get_resizeBytes a n i h

/-- The first resize retains every original byte needed by the second. -/
theorem resizeBytes_resizeBytes (a : ByteArray) (m n : Nat) (h : min n a.size ≤ m) :
    resizeBytes (resizeBytes a m) n = resizeBytes a n :=
  Proofs.Blob.Edit.resizeBytes_resizeBytes a m n h

theorem get_sliceBytes (a : ByteArray) (s : Span) (h : s.Fits a.size)
    (j : Nat) (hj : j < s.length) :
    (sliceBytes a s h)[j]'(by simpa) = a[s.start + j]'(by unfold Span.Fits Span.stop at h; omega) :=
  ByteArray.getElem_extract _

theorem sliceBytes_sliceBytes (a : ByteArray) (s t : Span) (hs : s.Fits a.size)
    (ht : t.Fits (sliceBytes a s hs).size) :
    sliceBytes (sliceBytes a s hs) t ht = a.extract (s.start + t.start) (s.start + t.stop) := by
  simp only [size_sliceBytes, Span.Fits] at ht
  rw [sliceBytes, sliceBytes, ByteArray.extract_extract, Nat.min_eq_left]
  exact Nat.add_le_add_left ht s.start

theorem nonoverlap_iff (s : Span) (i : Nat) :
    Nonoverlap s i ↔ ¬ ∃ j, s.start ≤ j ∧ j < s.stop ∧ i ≤ j ∧ j < i + s.length :=
  Proofs.Blob.Edit.nonoverlap_iff s i

theorem nonoverlap_empty (j i : Nat) : Nonoverlap ⟨j, 0⟩ i := Nat.le_total j i

theorem memmove?_eq_none (a : ByteArray) (s : Span) (i : Nat) :
    memmove? a s i = none ↔ ¬ (s.Fits a.size ∧ i + s.length ≤ a.size) :=
  memcpy?_eq_none a a s i

theorem memcpyWithin?_eq_none (a : ByteArray) (s : Span) (i : Nat) :
    memcpyWithin? a s i = none ↔ ¬ (Nonoverlap s i ∧ s.Fits a.size ∧ i + s.length ≤ a.size) := by
  by_cases h : Nonoverlap s i <;> simp [memcpyWithin?, h, memcpy?_eq_none]

theorem memcpyWithin?_eq_memmove? (a : ByteArray) (s : Span) (i : Nat) (h : Nonoverlap s i) :
    memcpyWithin? a s i = memmove? a s i := by simp [memcpyWithin?, memmove?, h]

section Copy

variable (a : ByteArray) (s : Span) (b : ByteArray) (i : Nat)
variable (ha : s.Fits a.size) (hb : i + s.length ≤ b.size)

/-- Exact contents, with the source slice taken before any change to the destination. -/
theorem copyBytes_snapshot :
    copyBytes a s b i ha hb =
      b.extract 0 i ++ sliceBytes a s ha ++ b.extract (i + s.length) b.size :=
  Proofs.Blob.Edit.snapshot a s b i ha hb

theorem segment?_copyBytes :
    segment? ⟨i, s.length⟩ (copyBytes a s b i ha hb) = some (sliceBytes a s ha) :=
  Proofs.Blob.Edit.copied a s b i ha hb

theorem copyBytes_unchanged (j : Nat) (hj : j < b.size) (outside : j < i ∨ i + s.length ≤ j) :
    (copyBytes a s b i ha hb)[j]'(by simpa) = b[j] :=
  Proofs.Blob.Edit.unchanged a s b i ha hb j hj outside

theorem copyBytes_zero (h : s.length = 0) : copyBytes a s b i ha hb = b :=
  Proofs.Blob.Edit.copyBytes_zero a s b i ha hb h

end Copy

theorem memcpy?_empty (a b : ByteArray) (j i : Nat) (ha : j ≤ a.size) (hb : i ≤ b.size) :
    memcpy? a ⟨j, 0⟩ b i = some b :=
  (memcpy?_copyBytes a ⟨j, 0⟩ b i ha hb).trans
    (congrArg some (copyBytes_zero a ⟨j, 0⟩ b i ha hb rfl))

/-- No executable byte provider is needed for this read criterion. -/
theorem readBoth_segment_canon {S T : Type _} [Image S] [Image T] [BlobLike S] [BlobLike T]
    (s : Span) (a : S) (b : T) :
    ReadBoth (segment s) a b ↔ segment? s (toBlob a).out = some (toBlob b).out :=
  (readBoth_iff_at (Silmaril.Canon.image a) (Silmaril.Canon.image b)).trans (segment_at _ _ _)

theorem memcpy_canon {S T U : Type _} [Image S] [Image T] [Image U]
    [BlobLike S] [BlobLike T] [BlobLike U] (a : S) (s : Span) (b : T) (i : Nat) (c : U) :
    Memcpy a s b i c ↔ memcpy? (toBlob a).out s (toBlob b).out i = some (toBlob c).out := by
  simp only [Memcpy, Silmaril.Image.satisfies_iff_canon]

@[simp] theorem out_truncate (a : Blob) (n : Nat) :
    (truncate a n).blob.out = truncateBytes a.out n := out_ofBytes _

@[simp] theorem out_resize (a : Blob) (n : Nat) :
    (resize a n).blob.out = resizeBytes a.out n := out_ofBytes _

theorem truncate_of_le (a : Blob) {n : Nat} (h : a.length ≤ n) :
    (truncate a n).blob = a :=
  out_inj ((out_truncate a n).trans (truncateBytes_of_le a.out h))

theorem truncate_truncate (a : Blob) (m n : Nat) :
    ((a.truncate m).blob.truncate n).blob = (a.truncate (min n m)).blob := by
  apply out_inj
  simp [truncateBytes_truncateBytes]

theorem resize_of_le (a : Blob) {n : Nat} (h : n ≤ a.length) :
    (resize a n).blob = (truncate a n).blob :=
  congrArg ofBytes (resizeBytes_of_le a.out h)

@[simp] theorem resize_length (a : Blob) : (resize a a.length).blob = a :=
  (resize_of_le a (Nat.le_refl _)).trans (truncate_of_le a (Nat.le_refl _))

theorem resize_resize (a : Blob) (m n : Nat) (h : min n a.length ≤ m) :
    (a.resize m).resize n = a.resize n := by
  apply FinBlob.ext; apply out_inj
  simpa [FinBlob.resize] using resizeBytes_resizeBytes a.out m n h

variable (a : Blob) (s : Span) (b : Blob) (i : Nat)
variable (ha : s.Fits a.length) (hb : i + s.length ≤ b.length)

@[simp] theorem out_slice : (slice a s ha).blob.out = sliceBytes a.out s ha := out_ofBytes _

@[simp] theorem out_memcpy :
    (memcpy a s b i ha hb).blob.out = copyBytes a.out s b.out i ha hb := out_ofBytes _

theorem readBoth_slice : ReadBoth (segment s) a (slice a s ha) :=
  (readBoth_segment_canon _ _ _).2
    ((segment?_sliceBytes _ _ ha).trans (congrArg some (out_slice a s ha).symm))

theorem memcpy_spec : Memcpy a s b i (memcpy a s b i ha hb) :=
  (memcpy_canon _ _ _ _ _).2
    ((memcpy?_copyBytes _ _ _ _ ha hb).trans (congrArg some (out_memcpy a s b i ha hb).symm))

theorem readBoth_memcpy :
    ReadBoth (segment ⟨i, s.length⟩) (memcpy a s b i ha hb) (slice a s ha) := by
  apply (readBoth_segment_canon _ _ _).2
  change segment? _ (memcpy a s b i ha hb).blob.out = some (slice a s ha).blob.out
  rw [out_memcpy, out_slice]; exact segment?_copyBytes _ _ _ _ _ _

theorem memcpy_zero (h : s.length = 0) : (memcpy a s b i ha hb).blob = b :=
  out_inj ((out_memcpy a s b i ha hb).trans (copyBytes_zero _ _ _ _ _ _ h))

end Silmaril.Blob

namespace Silmaril.FinBlob

variable {m n : Nat} (a : FinBlob m) (s : Span) (b : FinBlob n) (i : Nat)
variable (ha : s.Fits m) (hb : i + s.length ≤ n)

theorem truncate_of_le (k : Nat) (h : m ≤ k) :
    cast (Nat.min_eq_right h) (a.truncate k) = a :=
  ext (Blob.truncate_of_le a.blob (a.length_eq.symm ▸ h))

theorem truncate_truncate (k l : Nat) :
    cast (Nat.min_assoc l k m).symm ((a.truncate k).truncate l) = a.truncate (min l k) :=
  ext (Blob.truncate_truncate a.blob k l)

theorem resize_of_le (k : Nat) (h : k ≤ m) :
    a.resize k = cast (Nat.min_eq_left h) (a.truncate k) :=
  ext (Blob.resize_of_le a.blob (a.length_eq.symm ▸ h))

@[simp] theorem resize_self : a.resize m = a := by
  apply ext
  exact (congrArg (fun k => (a.blob.resize k).blob) a.length_eq.symm).trans (Blob.resize_length _)

theorem resize_resize (k l : Nat) (h : min l m ≤ k) :
    (a.resize k).resize l = a.resize l :=
  Blob.resize_resize a.blob k l (a.length_eq.symm ▸ h)

theorem readBoth_slice : Blob.ReadBoth (Blob.segment s) a (a.slice s ha) := by
  have h := Blob.readBoth_slice a.blob s (a.length_eq.symm ▸ ha)
  rw [Blob.readBoth_segment_canon] at h ⊢
  exact h

theorem memcpy_spec : Blob.Memcpy a s b i (a.memcpy s b i ha hb) := by
  have h := Blob.memcpy_spec a.blob s b.blob i (a.length_eq.symm ▸ ha) (b.length_eq.symm ▸ hb)
  rw [Blob.memcpy_canon] at h ⊢
  exact h

theorem readBoth_memcpy :
    Blob.ReadBoth (Blob.segment ⟨i, s.length⟩) (a.memcpy s b i ha hb) (a.slice s ha) := by
  have h := Blob.readBoth_memcpy a.blob s b.blob i (a.length_eq.symm ▸ ha) (b.length_eq.symm ▸ hb)
  rw [Blob.readBoth_segment_canon] at h ⊢
  exact h

theorem memcpy_zero (h : s.length = 0) : a.memcpy s b i ha hb = b :=
  ext (Blob.memcpy_zero a.blob s b.blob i _ _ h)

@[simp] theorem slice?_eq_none : a.slice? s = none ↔ ¬s.Fits m := by simp [slice?]

@[simp] theorem memcpy?_eq_none :
    a.memcpy? s b i = none ↔ ¬ (s.Fits m ∧ i + s.length ≤ n) := by simp [memcpy?]

@[simp] theorem memmove?_eq_none :
    a.memmove? s i = none ↔ ¬ (s.Fits m ∧ i + s.length ≤ m) := memcpy?_eq_none a s a i

@[simp] theorem memcpyWithin?_eq_none :
    a.memcpyWithin? s i = none ↔ ¬ (Blob.Nonoverlap s i ∧ s.Fits m ∧ i + s.length ≤ m) := by
  by_cases h : Blob.Nonoverlap s i <;> simp [memcpyWithin?, h]

/-- The checked edits agree with the concrete API, including its failure cases. -/
theorem slice?_out :
    (a.slice? s).map (fun x => x.blob.out) = Blob.segment? s a.blob.out := by
  have e : a.blob.out.size = m := a.length_eq
  by_cases h : s.Fits m <;> simp [slice?, slice, Blob.segment?, e, h, Blob.sliceBytes]

theorem memcpy?_out :
    (a.memcpy? s b i).map (fun x => x.blob.out) = Blob.memcpy? a.blob.out s b.blob.out i := by
  have e : a.blob.out.size = m := a.length_eq
  have f : b.blob.out.size = n := b.length_eq
  by_cases h : s.Fits m ∧ i + s.length ≤ n <;>
    simp [memcpy?, memcpy, Blob.memcpy?, e, f, h, Blob.copyBytes]

theorem memmove?_out :
    (a.memmove? s i).map (fun x => x.blob.out) = Blob.memmove? a.blob.out s i :=
  memcpy?_out a s a i

theorem memcpyWithin?_out :
    (a.memcpyWithin? s i).map (fun x => x.blob.out) = Blob.memcpyWithin? a.blob.out s i := by
  by_cases h : Blob.Nonoverlap s i <;>
    simp [memcpyWithin?, Blob.memcpyWithin?, h, memmove?_out, Blob.memmove?]

end Silmaril.FinBlob
