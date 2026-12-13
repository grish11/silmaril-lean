module

public import Silmaril.Prelude.Framing.Defs
public import Silmaril.Prelude.Blob.Sized.Thms
import Silmaril.Proofs.Prelude.Framing.Basic
import Silmaril.Proofs.Prelude.Framing.Packed
import Init.Data.ByteArray.Lemmas

/-! # Existence, extension and exact list framing -/

public section

namespace Silmaril

universe u v
variable {S : Type u} {V : Type v}

theorem valid_iff [Image V S] (v : V) : Valid S v ↔ ∃ s : S, IsImage s v :=
  ⟨fun h => h.exists_state, Valid.mk⟩

theorem Valid.of_image [Image V S] {s : S} {v : V} (h : IsImage s v) : Valid S v :=
  ⟨s, h⟩

namespace Blob

variable [Image S] {b p r : ByteArray} {n : Nat}

theorem validPrefix_iff_segment :
    ValidPrefix S b n ↔ ∃ p, segment? ⟨0, n⟩ b = some p ∧ Valid S (ofBytes p) := by
  simp [ValidPrefix, segment?, Span.Fits, Span.stop, and_assoc, exists_and_left]

theorem ValidPrefix.full (h : Valid S (ofBytes b)) : ValidPrefix S b b.size := by
  simpa [ValidPrefix] using h

theorem exists_minPrefix_iff : (∃ n, MinPrefix S b n) ↔ ∃ n, ValidPrefix S b n :=
  ⟨fun ⟨n, h⟩ => ⟨n, h.valid⟩, fun h => (Proofs.Prelude.Framing.exists_extrema h).1⟩

theorem exists_maxPrefix_iff : (∃ n, MaxPrefix S b n) ↔ ∃ n, ValidPrefix S b n :=
  ⟨fun ⟨n, h⟩ => ⟨n, h.valid⟩, fun h => (Proofs.Prelude.Framing.exists_extrema h).2⟩

theorem uniquePrefix_iff : UniquePrefix S b n ↔ MinPrefix S b n ∧ MaxPrefix S b n :=
  ⟨fun h => ⟨h.toMinPrefix, h.toMaxPrefix⟩,
    fun ⟨lo, hi⟩ => { toMinPrefix := lo, greatest := hi.greatest }⟩

theorem exists_uniquePrefix_iff [PrefixFree S] :
    (∃ n, UniquePrefix S b n) ↔ ∃ n, ValidPrefix S b n :=
  ⟨fun ⟨n, h⟩ => ⟨n, h.valid⟩, fun ⟨n, h⟩ => ⟨n, h.unique⟩⟩

/-- Realization somewhere is necessary. It does not check the bytes of this input. -/
theorem ValidPrefix.sizeSupport (h : ValidPrefix S b n) : SizeSupport S n := by
  obtain ⟨x, hx⟩ := h.2.exists_state
  exact ⟨x, _, hx, by simp [h.1]⟩

theorem ValidPrefix.eq_width [Sized S] (h : ValidPrefix S b n) : n = width S :=
  ((fixed_support n).1 h.sizeSupport).2.symm

instance [Sized S] : PrefixFree S :=
  ⟨fun h k => h.eq_width.trans k.eq_width.symm⟩

/-- Extension preserves exactly the candidates within the old bounds. -/
theorem validPrefix_append_iff (tail : ByteArray) (h : n ≤ b.size) :
    ValidPrefix S (b ++ tail) n ↔ ValidPrefix S b n :=
  Proofs.Prelude.Framing.prefix_append_iff tail h

theorem ValidPrefix.append (h : ValidPrefix S b n) (tail : ByteArray) :
    ValidPrefix S (b ++ tail) n := (validPrefix_append_iff tail h.1).2 h

theorem MinPrefix.append (h : MinPrefix S b n) (tail : ByteArray) :
    MinPrefix S (b ++ tail) n := Proofs.Prelude.Framing.min_append h tail

theorem UniquePrefix.append [PrefixFree S] (h : UniquePrefix S b n) (tail : ByteArray) :
    UniquePrefix S (b ++ tail) n := (h.valid.append tail).unique

variable {xs ys : List S} {x : S} {policy : Policy}

theorem Boundary.suffix_lt (h : Boundary S policy b n) (pos : 0 < n) :
    (b.extract n b.size).size < b.size := by
  have := h.valid.1
  simp only [ByteArray.size_extract, Nat.min_self]
  omega

@[simp] theorem shortest_image_iff :
    IsImage (Shortest.mk xs) (ofBytes b) ↔ Framed .shortest xs b := by
  change Framed .shortest xs (ofBytes b).out ↔ _
  rw [Erased.out_mk]

@[simp] theorem longest_image_iff :
    IsImage (Longest.mk xs) (ofBytes b) ↔ Framed .longest xs b := by
  change Framed .longest xs (ofBytes b).out ↔ _
  rw [Erased.out_mk]

theorem uniqueListImage_iff :
    @IsImage (List S) (uniqueListImage S) xs (ofBytes b) ↔ Framed .unique xs b := by
  change Framed .unique xs (ofBytes b).out ↔ _
  rw [Erased.out_mk]

@[simp] theorem framed_nil : Framed policy ([] : List S) b ↔ b = ByteArray.empty := Iff.rfl

theorem framed_cons_iff : Framed policy (x :: xs) b ↔
    ∃ p r : ByteArray, b = p ++ r ∧ Boundary S policy b p.size ∧ 0 < p.size ∧
      IsImage x (ofBytes p) ∧ Framed policy xs r :=
  Proofs.Prelude.Framing.cons_iff

theorem Framed.cons (rest : Framed policy xs r) (head : IsImage x (ofBytes p))
    (pos : 0 < p.size) (chosen : Boundary S policy (p ++ r) p.size) :
    Framed policy (x :: xs) (p ++ r) :=
  framed_cons_iff.2 ⟨p, r, rfl, chosen, pos, head, rest⟩

/-- Prefix freedom makes the head boundary stable under arbitrary lookahead. -/
theorem Framed.cons_unique [PrefixFree S] (rest : Framed .unique xs r)
    (head : IsImage x (ofBytes p)) (pos : 0 < p.size) : Framed .unique (x :: xs) (p ++ r) :=
  rest.cons head pos ((ValidPrefix.full (Valid.of_image head)).append r).unique

theorem Framed.of_unique (h : Framed .unique xs b) : Framed policy xs b :=
  Proofs.Prelude.Framing.of_unique h

theorem Framed.length_le (h : Framed policy xs b) : xs.length ≤ b.size :=
  Proofs.Prelude.Framing.length_le h

@[simp] theorem framed_empty : Framed policy xs ByteArray.empty ↔ xs = [] :=
  ⟨fun h => by simpa using h.length_le, fun h => by simp [h]⟩

/-- Deterministic boundaries identify states only with an inverse-functionality law. -/
theorem Framed.eq_of_injective (inj : ∀ {x y : S} {v : Blob}, IsImage x v → IsImage y v → x = y)
    (h : Framed policy xs b) (k : Framed policy ys b) : xs = ys :=
  Proofs.Prelude.Framing.eq_of_injective inj h k

/-- Every successful framing is an exact packed representation. -/
theorem Framed.sequenceImage (h : Framed policy xs b) : sequenceImage xs (ofBytes b) :=
  Proofs.Prelude.Framing.packed h

theorem sequenceImage_iff_concat [BlobLike S] {v : Blob} :
    sequenceImage xs v ↔ v = concat (xs.map toBlob) :=
  Proofs.Prelude.Framing.packed_iff_concat

/-- A sufficient condition for concatenation to preserve all the original splits. -/
theorem framed_iff_sequenceImage [PrefixFree S]
    (pos : ∀ {x : S} {v}, IsImage x v → 0 < length v) :
    Framed policy xs b ↔ sequenceImage xs (ofBytes b) :=
  ⟨Framed.sequenceImage, fun h => (Proofs.Prelude.Framing.of_packed pos h).of_unique⟩

/-- Agreement with the existing plain list image, including nondeterministic elements. -/
theorem framed_iff_list_image [Sized S] (pos : 0 < width S) :
    Framed policy xs b ↔ IsImage xs (ofBytes b) :=
  framed_iff_sequenceImage (fun h => (Sized.size_eq h).symm ▸ pos)

theorem uniqueListImage_iff_sequenceImage [PrefixFree S]
    (pos : ∀ {x : S} {v}, IsImage x v → 0 < length v) (xs : List S) (v : Blob) :
    @IsImage (List S) (uniqueListImage S) xs v ↔ sequenceImage xs v :=
  Proofs.Prelude.Framing.uniqueListImage_iff_sequenceImage pos xs v

theorem uniqueListSpec [PrefixFree S] [Bytes S] (pos : ∀ x : S, 0 < (bytes x).size)
    (xs : List S) :
    @CanonImage (List S) (uniqueListImage S) xs (ofBytes (sequenceBytes xs)) :=
  Proofs.Prelude.Framing.uniqueListSpec pos xs

/-- Local executable provider for `uniqueListImage S`. No inverse is required. -/
@[expose, instance_reducible] def uniqueListBytes (S : Type u) [Image S] [PrefixFree S] [Bytes S]
    (pos : ∀ x : S, 0 < (bytes x).size) : @Bytes (List S) (uniqueListImage S) :=
  letI := uniqueListImage S
  ⟨sequenceBytes, uniqueListSpec pos⟩

theorem uniqueListLen [PrefixFree S] [DynSized S] (pos : ∀ x : S, 0 < byteLength x)
    (xs : List S) :
    @HasLen (List S) (uniqueListImage S) xs (xs.map byteLength).sum :=
  Proofs.Prelude.Framing.uniqueListLen pos xs

/-- Add per-state lengths without materializing bytes. Images may be multivalued. -/
@[expose, instance_reducible] def uniqueListDynSized (S : Type u) [Image S] [PrefixFree S]
    [DynSized S] (pos : ∀ x : S, 0 < byteLength x) : @DynSized (List S) (uniqueListImage S) :=
  letI := uniqueListImage S
  ⟨fun xs => (xs.map byteLength).sum, fun xs => (uniqueListLen pos xs).inhabited,
    fun h => (uniqueListLen pos _).length_eq h⟩

end Blob
end Silmaril
