module

public import Silmaril.Prelude.Framing.Defs
public import Silmaril.Prelude.Blob.Sized.Thms
import Silmaril.Proofs.Prelude.Framing.Basic
import Init.Data.ByteArray.Lemmas

public section

namespace Silmaril.Proofs.Prelude.Framing

open Blob
universe u
variable {S : Type u} [Blob.Image S] {xs : List S} {b : ByteArray} {policy : Policy}

theorem packed (h : Framed policy xs b) : sequenceImage xs (ofBytes b) := by
  induction xs generalizing b with
  | nil => exact congrArg ofBytes h
  | cons x xs ih =>
    obtain ⟨p, r, rfl, _, _, head, rest⟩ := cons_iff.1 h
    exact ⟨ofBytes p, ofBytes r, head, ih rest, (append_ofBytes p r).symm⟩

theorem of_packed [PrefixFree S] (pos : ∀ {x : S} {v}, IsImage x v → 0 < length v)
    (h : sequenceImage xs (ofBytes b)) : Framed .unique xs b := by
  induction xs generalizing b with
  | nil => exact Erased.mk_inj.1 h
  | cons x xs ih =>
    obtain ⟨p, r, head, rest, eq⟩ := h
    have split : b = p.out ++ r.out := Erased.mk_inj.1 eq
    have valid : ValidPrefix S b p.out.size := by
      rw [split, validPrefix_byteArray_iff, ByteArray.extract_append_eq_left rfl]
      exact ⟨by simp, ⟨x, by simpa using head⟩⟩
    exact cons_iff.2 ⟨p.out, r.out, split, valid.unique, pos head,
      by simpa using head, ih (by simpa using rest)⟩

theorem packed_iff_concat [BlobLike S] {v : Blob} :
    sequenceImage xs v ↔ v = concat (xs.map toBlob) := by
  induction xs generalizing v with
  | nil => rfl
  | cons x xs ih =>
    simp [sequenceImage, Joined, Silmaril.Canon.spec, ih, toBlob]

private theorem packed_length [DynSized S] (xs : List S) :
    (∃ v, sequenceImage xs v) ∧
      (∀ {v}, sequenceImage xs v → length v = (xs.map byteLength).sum) := by
  induction xs with
  | nil =>
    refine ⟨⟨_, rfl⟩, ?_⟩
    rintro _ rfl
    simp
  | cons x xs ih =>
    obtain ⟨p, hp⟩ := (DynSized.inhabitedImage x).exists_image
    obtain ⟨r, hr⟩ := ih.1
    refine ⟨⟨append p r, p, r, hp, hr, rfl⟩, ?_⟩
    rintro _ ⟨_, _, head, rest, rfl⟩
    simp [DynSized.size_eq head, ih.2 rest]

theorem uniqueListImage_iff_sequenceImage [PrefixFree S]
    (pos : ∀ {x : S} {v}, IsImage x v → 0 < length v) (xs : List S) (v : Blob) :
    @Blob.IsImage (List S) (uniqueListImage S) xs v ↔ sequenceImage xs v := by
  change Framed .unique xs v.out ↔ _
  have eq : Framed .unique xs v.out ↔ sequenceImage xs (ofBytes v.out) :=
    ⟨packed, of_packed pos⟩
  simpa only [ofBytes, Erased.mk_out] using eq

theorem uniqueListSpec [PrefixFree S] [Bytes S] (pos : ∀ x : S, 0 < (bytes x).size)
    (xs : List S) :
    @Blob.CanonImage (List S) (uniqueListImage S) xs (ofBytes (sequenceBytes xs)) := by
  letI := uniqueListImage S
  letI : DynSized S := DynSized.ofBytes
  have eq := uniqueListImage_iff_sequenceImage (S := S)
    (fun {x} {_} h => (DynSized.size_eq h).symm ▸ pos x) xs
  have enc : concat (xs.map toBlob) = ofBytes (sequenceBytes xs) :=
    concat_toBlob_eq_ofBytes xs
  exact ⟨(eq _).2 (packed_iff_concat.2 enc.symm),
    fun h => (packed_iff_concat.1 ((eq _).1 h)).trans enc⟩

theorem uniqueListLen [PrefixFree S] [DynSized S] (pos : ∀ x : S, 0 < byteLength x)
    (xs : List S) :
    @HasLen (List S) (uniqueListImage S) xs (xs.map byteLength).sum := by
  letI := uniqueListImage S
  have eq := uniqueListImage_iff_sequenceImage (S := S)
    (fun {x} {_} h => (DynSized.size_eq h).symm ▸ pos x) xs
  obtain ⟨⟨v, hv⟩, len⟩ := packed_length xs
  exact ⟨⟨⟨v, (eq _).2 hv⟩⟩, fun h => len ((eq _).1 h)⟩

end Silmaril.Proofs.Prelude.Framing
