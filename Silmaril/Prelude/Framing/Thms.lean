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

universe w
variable [Image S] {T : Type v} [Image T] [BlobLike T] {input : T}
variable {U : Type w} [Image U] [BlobLike U] {other : U} {b p r : ByteArray} {n : Nat}

theorem validPrefix_congr (eq : toBlob input = toBlob other) :
    ValidPrefix S input n ↔ ValidPrefix S other n := by
  rw [validPrefix_iff, validPrefix_iff, eq]

theorem validPrefix_iff_segment :
    ValidPrefix S input n ↔ ∃ p, segment? ⟨0, n⟩ (toBlob input).out = some p ∧
      Valid S (ofBytes p) := by
  simp [validPrefix_iff, segment?, Span.Fits, Span.stop, and_assoc, exists_and_left]

theorem validPrefix_bytes_iff [Bytes T] :
    ValidPrefix S input n ↔ ValidPrefix S (bytes input) n :=
  validPrefix_congr (toBlob_eq_ofBytes input)

theorem ValidPrefix.full (h : Valid S (ofBytes b)) : ValidPrefix S b b.size := by
  simpa [validPrefix_byteArray_iff] using h

theorem validPrefix_iff_bytes_append [Bytes S] :
    ValidPrefix S b n ↔ ∃ x : S, ∃ r : ByteArray, b = bytes x ++ r ∧ (bytes x).size = n :=
  Proofs.Prelude.Framing.prefix_bytes_append

theorem MinPrefix.transfer (h : MinPrefix S input n) (eq : toBlob input = toBlob other) :
    MinPrefix S other n :=
  { toValidPrefix := (validPrefix_congr eq).1 h.toValidPrefix
    least := fun k => h.least ((validPrefix_congr eq).2 k) }

theorem MaxPrefix.transfer (h : MaxPrefix S input n) (eq : toBlob input = toBlob other) :
    MaxPrefix S other n :=
  { toValidPrefix := (validPrefix_congr eq).1 h.toValidPrefix
    greatest := fun k => h.greatest ((validPrefix_congr eq).2 k) }

theorem UniquePrefix.transfer (h : UniquePrefix S input n) (eq : toBlob input = toBlob other) :
    UniquePrefix S other n :=
  { toValidPrefix := (validPrefix_congr eq).1 h.toValidPrefix
    only := fun k => h.only ((validPrefix_congr eq).2 k) }

theorem uniquePrefix_iff :
    UniquePrefix S input n ↔ MinPrefix S input n ∧ MaxPrefix S input n :=
  ⟨fun h => ⟨h.toMinPrefix, h.toMaxPrefix⟩, fun ⟨lo, hi⟩ =>
    { toValidPrefix := lo.toValidPrefix, only := fun k => Nat.le_antisymm (hi.greatest k) (lo.least k) }⟩

instance : MinPrefixes S := ⟨fun h => (Proofs.Prelude.Framing.exists_extrema h).1⟩
instance : MaxPrefixes S := ⟨fun h => (Proofs.Prelude.Framing.exists_extrema h).2⟩
instance [PrefixFree S] : UniquePrefixes S := ⟨fun ⟨n, h⟩ => ⟨n, h.unique⟩⟩

/-- Only the forward instance from prefix freedom is registered. -/
theorem uniquePrefixes_iff_prefixFree : UniquePrefixes S ↔ PrefixFree S :=
  ⟨fun h => ⟨fun m n => let ⟨_, k⟩ := h.onBytes ⟨_, m⟩; (k.only m).trans (k.only n).symm⟩,
    fun _ => inferInstance⟩

theorem exists_minPrefix_iff [MinPrefixes S] :
    (∃ n, MinPrefix S input n) ↔ ∃ n, ValidPrefix S input n :=
  ⟨fun ⟨n, h⟩ => ⟨n, h.toValidPrefix⟩, fun ⟨n, h⟩ =>
    let ⟨k, hk⟩ := MinPrefixes.onBytes ⟨n, validPrefix_out_iff.2 h⟩
    ⟨k, hk.transfer (Blob.ofBytes_out (toBlob input))⟩⟩

theorem exists_maxPrefix_iff [MaxPrefixes S] :
    (∃ n, MaxPrefix S input n) ↔ ∃ n, ValidPrefix S input n :=
  ⟨fun ⟨n, h⟩ => ⟨n, h.toValidPrefix⟩, fun ⟨n, h⟩ =>
    let ⟨k, hk⟩ := MaxPrefixes.onBytes ⟨n, validPrefix_out_iff.2 h⟩
    ⟨k, hk.transfer (Blob.ofBytes_out (toBlob input))⟩⟩

theorem exists_uniquePrefix_iff [UniquePrefixes S] :
    (∃ n, UniquePrefix S input n) ↔ ∃ n, ValidPrefix S input n :=
  ⟨fun ⟨n, h⟩ => ⟨n, h.toValidPrefix⟩, fun ⟨n, h⟩ =>
    let ⟨k, hk⟩ := UniquePrefixes.onBytes ⟨n, validPrefix_out_iff.2 h⟩
    ⟨k, hk.transfer (Blob.ofBytes_out (toBlob input))⟩⟩

/-- Realization somewhere is necessary. It does not check the bytes of this input. -/
theorem ValidPrefix.sizeSupport (h : ValidPrefix S input n) : SizeSupport S n := by
  obtain ⟨x, hx⟩ := h.represented.exists_state
  exact ⟨x, _, hx, by simp [h.fits]⟩

theorem ValidPrefix.eq_width [Sized S] (h : ValidPrefix S input n) : n = width S :=
  ((fixed_support n).1 h.sizeSupport).2.symm

instance [Sized S] : PrefixFree S :=
  ⟨fun h k => h.eq_width.trans k.eq_width.symm⟩

/-- Extension preserves exactly the candidates within the old bounds. -/
theorem validPrefix_append_iff (tail : ByteArray) (h : n ≤ b.size) :
    ValidPrefix S (b ++ tail) n ↔ ValidPrefix S b n :=
  Proofs.Prelude.Framing.prefix_append_iff tail h

theorem ValidPrefix.append (h : ValidPrefix S b n) (tail : ByteArray) :
    ValidPrefix S (b ++ tail) n := (validPrefix_append_iff tail h.bound).2 h

theorem MinPrefix.append (h : MinPrefix S b n) (tail : ByteArray) :
    MinPrefix S (b ++ tail) n := Proofs.Prelude.Framing.min_append h tail

theorem UniquePrefix.append [PrefixFree S] (h : UniquePrefix S b n) (tail : ByteArray) :
    UniquePrefix S (b ++ tail) n := (h.toValidPrefix.append tail).unique

theorem uniquePrefix_sequenceBytes [PrefixFree S] [Bytes S] (x : S) (xs : List S) :
    UniquePrefix S (sequenceBytes (x :: xs)) (bytes x).size :=
  (validPrefix_iff_bytes_append.2 ⟨x, sequenceBytes xs, rfl, rfl⟩).unique

variable {xs ys : List S} {x : S} {policy : Policy}

theorem Boundary.suffix_lt (h : Boundary S policy b n) (pos : 0 < n) :
    (b.extract n b.size).size < b.size := by
  have := h.valid.bound
  simp only [ByteArray.size_extract, Nat.min_self]
  omega

@[simp] theorem shortest_image_iff :
    IsImage (Shortest.mk xs) (ofBytes b) ↔ Framed .shortest xs b := by
  change Framed .shortest xs (ofBytes b).out ↔ _
  rw [Blob.out_ofBytes]

@[simp] theorem longest_image_iff :
    IsImage (Longest.mk xs) (ofBytes b) ↔ Framed .longest xs b := by
  change Framed .longest xs (ofBytes b).out ↔ _
  rw [Blob.out_ofBytes]

theorem uniqueListImage_iff :
    @IsImage (List S) (uniqueListImage S) xs (ofBytes b) ↔ Framed .unique xs b := by
  change Framed .unique xs (ofBytes b).out ↔ _
  rw [Blob.out_ofBytes]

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
