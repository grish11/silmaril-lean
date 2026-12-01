module

public import Silmaril.Prelude.Pages.Defs
import Init.Data.List.Nat.TakeDrop
import Init.Omega

/-! Proofs for `Silmaril.Prelude.Pages.Thms`. -/

@[expose] public section

namespace Silmaril.Proofs.Prelude.Pages

open Silmaril Silmaril.KBytes Silmaril.KPage

/-! ## List auxiliaries -/

/-- `l.take (m + n) = l.take m ++ (l.drop m).take n`. -/
theorem take_add (l : List α) (m n : Nat) :
    l.take (m + n) = l.take m ++ (l.drop m).take n := by
  induction l generalizing m n with
  | nil => simp
  | cons hd tl ih =>
    cases m with
    | zero => simp
    | succ m => simp [List.take, List.drop, ih m n]

/-- Reconstruct a list from take, element, drop. -/
theorem take_elem_drop (l : List α) (i : Nat) (h : i < l.length) :
    l.take i ++ [l[i]'h] ++ l.drop (i + 1) = l := by
  have h1 : l.drop i = l[i]'h :: l.drop (i + 1) := List.getElem_cons_drop h
  rw [← List.take_append_drop i l, ← h1]
  simp [List.append_assoc]

/-- The element at position `i` in `take i ++ [a] ++ drop (i+1)` is `a`. -/
theorem getElem_insert_mid (l : List α) (i : Nat) (a : α) (h : i < l.length)
    {h' : i < (l.take i ++ [a] ++ l.drop (i + 1)).length} :
    (l.take i ++ [a] ++ l.drop (i + 1))[i]'h' = a := by
  have htk : (l.take i).length = i := List.length_take_of_le h.le
  rw [List.getElem_append_right (by omega)]
  simp [htk]

/-- Elements at positions `j < i` in `take i ++ [a] ++ drop (i+1)` are unchanged. -/
theorem getElem_insert_lt (l : List α) (i j : Nat) (a : α)
    (hj : j < i) (hi : i < l.length)
    {h' : j < (l.take i ++ [a] ++ l.drop (i + 1)).length} :
    (l.take i ++ [a] ++ l.drop (i + 1))[j]'h' = l[j]'(Nat.lt_trans hj hi) := by
  have htk : (l.take i).length = i := List.length_take_of_le hi.le
  rw [List.getElem_append_left (by omega)]
  exact List.getElem_take (by omega)

/-- Elements at positions `j > i` in `take i ++ [a] ++ drop (i+1)` are unchanged. -/
theorem getElem_insert_gt (l : List α) (i j : Nat) (a : α)
    (hj : j < l.length) (hi : i < j)
    {h' : j < (l.take i ++ [a] ++ l.drop (i + 1)).length} :
    (l.take i ++ [a] ++ l.drop (i + 1))[j]'h' = l[j]'hj := by
  have htk : (l.take i).length = i := List.length_take_of_le (Nat.le_of_lt (Nat.lt_trans hi hj))
  rw [List.getElem_append_right (by omega)]
  simp only [htk]
  rw [List.getElem_append_right (by omega)]
  simp only [List.length_singleton]
  rw [List.getElem_drop (by omega)]
  congr 1; omega

/-! ## UInt8 round-trip -/

/-- `UInt8.ofNat v.toNat = v`. -/
theorem UInt8_ofNat_toNat (v : UInt8) : UInt8.ofNat v.toNat = v := by
  apply UInt8.ext
  simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt v.isLt]

/-! ## unpack zero -/

theorem unpack_zero : ∀ (k : Nat), KBytes.unpack k 0 = List.replicate k (0 : UInt8)
  | 0 => rfl
  | k + 1 => by simp [KBytes.unpack, unpack_zero k]

theorem toList_zeros_eq (k : Nat) :
    (KBytes.zeros k).toList = List.replicate k (0 : UInt8) := by
  simp [KBytes.zeros, KBytes.toList, unpack_zero]

/-! ## KPage.toList properties -/

theorem length_toList {n : Nat} (p : KPage n) : p.toList.length = n :=
  (KBytes.length_toList p.val p.wf).trans p.len_eq

theorem toList_zeros (n : Nat) : (KPage.zeros n).toList = List.replicate n (0 : UInt8) :=
  toList_zeros_eq n

/-! ## KPage.page_get as list lookup -/

/-- `page_get` reads the byte at position `i.val` in `toList`. -/
theorem page_get_eq_toList {n : Nat} (p : KPage n) (i : Fin n) :
    p.page_get i = p.toList[i.val]'(length_toList p ▸ i.isLt) := by
  simp only [KPage.page_get, KPage.toList]
  have h_wf := p.wf
  have h_len : p.val.toList.length = n :=
    (KBytes.length_toList p.val h_wf).trans p.len_eq
  have hi : i.val < p.val.toList.length := by omega
  -- get?_eq connects the byte to toList
  have h1 : p.val.get? i.val = p.val.toList[i.val]? := KBytes.get?_eq p.val h_wf i.val
  have h2 : p.val.get? i.val = some (UInt8.ofNat (p.val.byte i.val)) := by
    unfold KBytes.get?
    exact if_pos (p.len_eq ▸ i.isLt)
  rw [h2] at h1
  rw [List.getElem?_eq_getElem hi] at h1
  exact Option.some.inj h1

/-! ## KPage.page_set: toList after set -/

/-- `mid = KBytes.leaf 1 v.toNat` has toList `[v]`. -/
private theorem toList_mid (v : UInt8) :
    (KBytes.leaf 1 v.toNat).toList = [v] := by
  simp [KBytes.toList, KBytes.unpack, UInt8_ofNat_toNat]

/-- After `page_set`, the byte list is `take i ++ [v] ++ drop (i+1)`. -/
theorem toList_page_set {n : Nat} (p : KPage n) (i : Fin n) (v : UInt8) :
    (p.page_set i v).toList =
      p.toList.take i.val ++ [v] ++ p.toList.drop (i.val + 1) := by
  simp only [KPage.page_set, KPage.toList]
  rw [KBytes.toList_append, KBytes.toList_append]
  -- left.toList
  rw [KBytes.toList_slice p.val 0 i.val p.wf (by rw [p.len_eq]; omega)]
  simp only [List.drop_zero]
  -- right.toList
  rw [KBytes.toList_slice p.val (i.val + 1) (n - i.val - 1) p.wf (by rw [p.len_eq]; omega)]
  -- (drop (i.val+1)).take (n-i.val-1) = drop (i.val+1) since |drop (i.val+1)| = n-i.val-1
  have h_len : p.val.toList.length = n :=
    (KBytes.length_toList p.val p.wf).trans p.len_eq
  rw [List.take_of_length_le (by simp [h_len]; omega)]
  -- mid.toList = [v]
  rw [toList_mid]

/-! ## LawfulPageLike for KPage -/

/-- `page_get` after `page_set` at the same index returns the written value. -/
theorem KPage_get_set {n : Nat} (p : KPage n) (i : Fin n) (v : UInt8) :
    (p.page_set i v).page_get i = v := by
  have h : i.val < p.toList.length := length_toList p ▸ i.isLt
  rw [page_get_eq_toList (p.page_set i v) ⟨i.val, length_toList (p.page_set i v) ▸ i.isLt⟩,
      toList_page_set]
  simp only [Fin.coe_mk]
  exact getElem_insert_mid p.toList i.val v h

/-- `page_get` after `page_set` at a different index is unchanged. -/
theorem KPage_get_set_ne {n : Nat} (p : KPage n) (i j : Fin n) (v : UInt8) (hne : i ≠ j) :
    (p.page_set j v).page_get i = p.page_get i := by
  have hi : i.val < p.toList.length := length_toList p ▸ i.isLt
  have hj : j.val < p.toList.length := length_toList p ▸ j.isLt
  have hval : i.val ≠ j.val := Fin.val_ne_of_ne hne
  rw [page_get_eq_toList (p.page_set j v) ⟨i.val, length_toList (p.page_set j v) ▸ i.isLt⟩,
      page_get_eq_toList p ⟨i.val, hi⟩, toList_page_set]
  simp only [Fin.coe_mk]
  rcases Nat.lt_or_gt_of_ne hval with hlt | hgt
  · exact getElem_insert_lt p.toList j.val i.val v hlt j.isLt
  · exact getElem_insert_gt p.toList j.val i.val v i.isLt hgt

/-- `page_set` at the current value leaves `toList` unchanged. -/
theorem KPage_set_get_toList {n : Nat} (p : KPage n) (i : Fin n) :
    (p.page_set i (p.page_get i)).toList = p.toList := by
  rw [toList_page_set, page_get_eq_toList p ⟨i.val, length_toList p ▸ i.isLt⟩]
  simp only [Fin.coe_mk]
  exact take_elem_drop p.toList i.val (length_toList p ▸ i.isLt)

/-! ## frameFullAux properties -/

/-- `frameFullAux b hb n hn k off` has exactly `k` pages when `off + k * n ≤ b.len`. -/
theorem frameFullAux_length (b : KBytes) (hb : b.wf = true) (n : Nat) (hn : 0 < n) :
    ∀ (k off : Nat), off + k * n ≤ b.len →
    (KBytes.frameFullAux b hb n hn k off).length = k := by
  intro k; induction k with
  | zero => simp [KBytes.frameFullAux]
  | succ k ih =>
    intro off h
    simp only [KBytes.frameFullAux, if_pos (show off + n ≤ b.len by omega),
      List.length_cons, ih (off + n) (by omega)]

/-- Joining the `toList` of all full pages gives `(b.toList.drop off).take (k * n)`. -/
theorem frameFullAux_join (b : KBytes) (hb : b.wf = true) (n : Nat) (hn : 0 < n) :
    ∀ (k off : Nat), off + k * n ≤ b.len →
    ((KBytes.frameFullAux b hb n hn k off).map KPage.toList).join =
      (b.toList.drop off).take (k * n) := by
  intro k; induction k with
  | zero => simp [KBytes.frameFullAux]
  | succ k ih =>
    intro off h
    simp only [KBytes.frameFullAux, if_pos (show off + n ≤ b.len by omega),
      List.map_cons, List.join_cons, KPage.toList]
    rw [KBytes.toList_slice b off n hb (by omega), ih (off + n) (by omega),
        List.drop_drop]
    -- (b.toList.drop off).take n ++ (b.toList.drop (off + n)).take (k * n)
    -- = (b.toList.drop off).take (n + k * n) = (b.toList.drop off).take (Nat.succ k * n)
    rw [← take_add (b.toList.drop off) n (k * n)]
    congr 1; ring

/-- Index law: the i-th full page (0-indexed) contains bytes at `off + i * n`. -/
theorem frameFullAux_get {n : Nat} (b : KBytes) (hb : b.wf = true) (hn : 0 < n) :
    ∀ (k off i : Nat) (hi : i < k)
        (hki : off + k * n ≤ b.len)
        (h : i < (KBytes.frameFullAux b hb n hn k off).length),
    ((KBytes.frameFullAux b hb n hn k off)[i]'h).toList =
      (b.toList.drop (off + i * n)).take n := by
  intro k; induction k with
  | zero => intro off i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ k ih =>
    intro off i hi hki h
    simp only [KBytes.frameFullAux, if_pos (show off + n ≤ b.len by omega)]
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, KPage.toList]
      rw [KBytes.toList_slice b off n hb (by omega)]
      simp
    | succ i =>
      simp only [List.getElem_cons_succ]
      rw [ih (off + n) i (by omega) (by omega) (by
        rw [frameFullAux_length b hb n hn k (off + n) (by omega)]
        exact Nat.lt_of_succ_lt_succ hi)]
      congr 1; omega

end Silmaril.Proofs.Prelude.Pages
