module

public import Silmaril.Prelude.Framing.Defs
import Init.Data.ByteArray.Lemmas

public section

namespace Silmaril.Proofs.Prelude.Framing

open Blob
universe u
variable {S : Type u} [Blob.Image S] {b : ByteArray} {n : Nat}

private theorem exists_least (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ k, P k → n ≤ k := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases earlier : ∃ k, k < n ∧ P k
    · obtain ⟨k, hk, pk⟩ := earlier
      exact ih k hk pk
    · exact ⟨n, hn, fun k pk => Nat.le_of_not_gt (fun hk => earlier ⟨k, hk, pk⟩)⟩

theorem exists_extrema (h : ∃ n, ValidPrefix S b n) :
    (∃ n, MinPrefix S b n) ∧ (∃ n, MaxPrefix S b n) := by
  obtain ⟨lo, pl, least⟩ := exists_least (ValidPrefix S b) h
  -- The longest valid prefix leaves the fewest bytes.
  let remaining := fun k => ∃ n, ValidPrefix S b n ∧ n + k = b.size
  have rem {n} (p : ValidPrefix S b n) : remaining (b.size - n) :=
    ⟨n, p, Nat.add_sub_of_le p.bound⟩
  obtain ⟨_, ⟨hi, ph, size⟩, fewest⟩ := exists_least remaining ⟨_, rem pl⟩
  refine ⟨⟨lo, { toValidPrefix := pl, least := fun k => least _ k }⟩,
    ⟨hi, { toValidPrefix := ph, greatest := fun k => ?_ }⟩⟩
  have := fewest _ (rem k)
  have := k.bound
  omega

theorem prefix_append_iff (tail : ByteArray) (h : n ≤ b.size) :
    ValidPrefix S (b ++ tail) n ↔ ValidPrefix S b n := by
  have fit : n ≤ b.size + tail.size := by omega
  simp [validPrefix_byteArray_iff, fit, h, ByteArray.extract_append, Nat.sub_eq_zero_of_le h]

theorem min_append (h : MinPrefix S b n) (tail : ByteArray) : MinPrefix S (b ++ tail) n := by
  refine { toValidPrefix := (prefix_append_iff tail h.toValidPrefix.bound).2 h.toValidPrefix,
           least := fun {k} hk => ?_ }
  by_cases fits : k ≤ b.size
  · exact h.least ((prefix_append_iff tail fits).1 hk)
  · exact Nat.le_trans h.toValidPrefix.bound (Nat.le_of_not_ge fits)

theorem prefix_bytes_append [Bytes S] :
    ValidPrefix S b n ↔ ∃ x : S, ∃ r : ByteArray, b = bytes x ++ r ∧ (bytes x).size = n := by
  rw [validPrefix_byteArray_iff]
  constructor
  · rintro ⟨fit, ⟨x, hx⟩⟩
    have eq := Blob.ofBytes_inj.1 ((Bytes.spec x).only hx)
    refine ⟨x, b.extract n b.size, ?_, ?_⟩ <;> simp [← eq, ByteArray.extract_append_extract, fit]
  · rintro ⟨x, r, rfl, rfl⟩
    rw [ByteArray.extract_append_eq_left rfl]
    exact ⟨by simp, ⟨x, (Bytes.spec x).mem⟩⟩

variable {xs ys : List S} {x : S} {policy : Policy}

theorem cons_iff : Framed policy (x :: xs) b ↔
    ∃ p r : ByteArray, b = p ++ r ∧ Boundary S policy b p.size ∧ 0 < p.size ∧
      IsImage x (ofBytes p) ∧ Framed policy xs r := by
  constructor
  · rintro ⟨n, hn, pos, img, rest⟩
    have fit := hn.valid.bound
    have len : (b.extract 0 n).size = n := by simp [fit]
    refine ⟨b.extract 0 n, b.extract n b.size, ?_, len.symm ▸ hn, len.symm ▸ pos, img, rest⟩
    simp [ByteArray.extract_append_extract, fit]
  · rintro ⟨p, r, rfl, hn, pos, img, rest⟩
    refine ⟨p.size, hn, pos, ?_, ?_⟩
    · rwa [ByteArray.extract_append_eq_left rfl]
    · rwa [ByteArray.extract_append_eq_right rfl ByteArray.size_append]

theorem length_le (h : Framed policy xs b) : xs.length ≤ b.size := by
  induction xs generalizing b with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨p, r, rfl, _, pos, _, rest⟩ := cons_iff.mp h
    have := ih rest
    simp only [List.length_cons, ByteArray.size_append]
    omega

theorem of_unique (h : Framed .unique xs b) : Framed policy xs b := by
  induction xs generalizing b with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨n, hn, pos, img, rest⟩ := h
    refine ⟨n, ?_, pos, img, ih rest⟩
    cases policy
    · exact hn.toMinPrefix
    · exact hn.toMaxPrefix
    · exact hn

theorem eq_of_injective (inj : ∀ {x y : S} {v : Blob}, IsImage x v → IsImage y v → x = y)
    (h : Framed policy xs b) (k : Framed policy ys b) : xs = ys := by
  induction xs generalizing b ys with
  | nil =>
    have := length_le k
    simp [show b = ByteArray.empty from h] at this
    exact this.symm
  | cons x xs ih =>
    cases ys with
    | nil =>
      have := length_le h
      simp [show b = ByteArray.empty from k] at this
    | cons y ys =>
      obtain ⟨m, hm, _, hx, hxs⟩ := h
      obtain ⟨n, hn, _, hy, hys⟩ := k
      cases hm.eq_length hn
      rw [inj hx hy, ih hxs hys]

end Silmaril.Proofs.Prelude.Framing
