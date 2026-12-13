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
      rw [split, ValidPrefix, ByteArray.extract_append_eq_left rfl]
      exact ⟨by simp, ⟨x, by simpa using head⟩⟩
    exact cons_iff.2 ⟨p.out, r.out, split, valid.unique, pos head,
      by simpa using head, ih (by simpa using rest)⟩

theorem packed_iff_concat [BlobLike S] {v : Blob} :
    sequenceImage xs v ↔ v = concat (xs.map toBlob) := by
  induction xs generalizing v with
  | nil => rfl
  | cons x xs ih =>
    simp [sequenceImage, Joined, Silmaril.Canon.spec, ih, toBlob]

end Silmaril.Proofs.Prelude.Framing
