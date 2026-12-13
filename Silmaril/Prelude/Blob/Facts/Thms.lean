module

public import Silmaril.Prelude.Blob.Facts.Defs
public import Silmaril.Prelude.Blob.Operations.Thms
public import Silmaril.Prelude.Image.Facts.Thms
public import Silmaril.Prelude.Image.Partial.Thms
import Silmaril.Proofs.Prelude.Blob.Facts.Copy

/-! # Reducing byte observations to executable tests -/

public section

namespace Silmaril.Blob

theorem length_eq_zero_iff (b : Blob) : length b = 0 ↔ b = zero 0 := by
  rw [length, ByteArray.size_eq_zero_iff]
  exact ⟨fun h => Erased.out_inj (h.trans (Erased.out_mk _).symm),
    fun h => h ▸ Erased.out_mk _⟩

theorem memcpy?_eq_none (a b : ByteArray) (span : Span) (i : Nat) :
    memcpy? a span b i = none ↔ ¬ (span.Fits a.size ∧ i + span.length ≤ b.size) := by
  simp [memcpy?]

theorem memcpy?_size {a b c : ByteArray} {span : Span} {i : Nat}
    (h : memcpy? a span b i = some c) : c.size = b.size :=
  Proofs.Blob.memcpy?_size h

universe u v w
variable {S : Type u} {T : Type v} {U : Type w} [Image S] [Image T] [Image U]

theorem isEmpty_iff (s : S) : IsEmpty s ↔ HasLen s 0 :=
  ⟨fun h => (hasLen_iff h).2 (length_zero 0), fun h =>
    let uniq := fun {b} hb => (length_eq_zero_iff b).1 (h.length_eq hb)
    let ⟨_, hb⟩ := h.inhabited.exists_image
    ⟨uniq hb ▸ hb, uniq⟩⟩

theorem appends_iff [BlobLike S] [BlobLike T] [BlobLike U] (s : S) (t : T) (r : U) :
    Appends s t r ↔ toBlob r = append (toBlob s) (toBlob t) :=
  Silmaril.Image.appends_iff s t r

theorem catenates_iff [BlobLike S] [BlobLike T] (xs : List S) (t : T) :
    Catenates xs t ↔ toBlob t = concat (xs.map toBlob) := canonImage_iff_canon

theorem Appends.isPrefix [BlobLike S] [BlobLike T] [BlobLike U]
    {s : S} {t : T} {r : U} (h : Appends s t r) : IsPrefix s r := by
  rw [IsPrefix, Silmaril.Image.satisfies_iff_canon, Silmaril.Image.satisfies_iff_canon]
  exact ⟨toBlob t, ((appends_iff s t r).1 h).symm⟩

theorem Appends.isSuffix [BlobLike S] [BlobLike T] [BlobLike U]
    {s : S} {t : T} {r : U} (h : Appends s t r) : IsSuffix t r := by
  rw [IsSuffix, Silmaril.Image.satisfies_iff_canon, Silmaril.Image.satisfies_iff_canon]
  exact ⟨toBlob s, ((appends_iff s t r).1 h).symm⟩

variable [Bytes S] [Bytes T] [Bytes U]

theorem satisfies_iff_bytes (s : S) (p : Blob → Prop) :
    Silmaril.Image.Satisfies s p ↔ p (ofBytes (bytes s)) :=
  Silmaril.Image.satisfies_iff (Bytes.spec s)

theorem catenates_iff_bytes (xs : List S) (t : T) :
    Catenates xs t ↔ bytes t = concatBytes (xs.map bytes) := by
  rw [catenates_iff]
  change ofBytes (bytes t) = concat (xs.map (ofBytes ∘ bytes)) ↔ _
  rw [← List.map_map, concat_ofBytes, Erased.mk_inj]

theorem memcpy_iff (s : S) (span : Span) (t : T) (i : Nat) (r : U) :
    Memcpy s span t i r ↔ memcpy? (bytes s) span (bytes t) i = some (bytes r) := by
  simp only [Memcpy, satisfies_iff_bytes, ofBytes, Erased.out_mk]

theorem memchr_iff (s : S) (needle : UInt8) (result : Option Nat) :
    Memchr s needle result ↔ memchr (bytes s) needle = result := by
  simp only [Memchr, satisfies_iff_bytes, ofBytes, Erased.out_mk]

theorem memcmp_iff (s : S) (t : T) (result : Ordering) :
    Memcmp s t result ↔ memcmp (bytes s) (bytes t) = result := by
  simp only [Memcmp, satisfies_iff_bytes, ofBytes, Erased.out_mk]

theorem memcmp_eq_iff (s : S) (t : T) : Memcmp s t .eq ↔ ValEq s t := by
  rw [memcmp_iff, memcmp, Std.compare_eq_iff_eq, valEq_iff_bytes_eq]

theorem memcmpAt_iff (s : S) (i : Nat) (t : T) (j n : Nat) (result : Ordering) :
    MemcmpAt s i t j n result ↔ memcmpAt? (bytes s) i (bytes t) j n = some result := by
  simp only [MemcmpAt, satisfies_iff_bytes, ofBytes, Erased.out_mk]

end Silmaril.Blob
