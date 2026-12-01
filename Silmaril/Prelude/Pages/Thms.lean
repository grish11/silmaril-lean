module

public import Silmaril.Prelude.Pages.Defs
import Silmaril.Proofs.Prelude.Pages.Basic
import Init.Data.Nat.Div

/-! # Page-structured collections and KBytes framing: main theorems

Every theorem here is specified against `KPage.toList` (the byte list). Proofs are in
`Silmaril.Proofs.Prelude.Pages.Basic`.
-/

@[expose] public section

namespace Silmaril

open Silmaril.Proofs.Prelude.Pages

/-! ## KPage: byte count -/

/-- `toList` has exactly `n` bytes. -/
theorem KPage.length_toList {n : Nat} (p : KPage n) : p.toList.length = n :=
  length_toList p

/-- The all-zero page contains `n` zeros. -/
theorem KPage.toList_zeros (n : Nat) :
    (KPage.zeros n).toList = List.replicate n (0 : UInt8) :=
  toList_zeros n

/-! ## KPage: PageLike laws -/

/-- `page_get` reads the byte at position `i.val` in `toList`. -/
theorem KPage.page_get_eq_toList {n : Nat} (p : KPage n) (i : Fin n) :
    p.page_get i = p.toList[i.val]'(p.length_toList ▸ i.isLt) :=
  page_get_eq_toList p i

/-- `page_set` replaces byte `i.val` with `v` in `toList`. -/
theorem KPage.toList_page_set {n : Nat} (p : KPage n) (i : Fin n) (v : UInt8) :
    (p.page_set i v).toList =
      p.toList.take i.val ++ [v] ++ p.toList.drop (i.val + 1) :=
  toList_page_set p i v

/-- Reading back a written byte returns `v`. -/
theorem KPage.get_set {n : Nat} (p : KPage n) (i : Fin n) (v : UInt8) :
    (p.page_set i v).page_get i = v :=
  KPage_get_set p i v

/-- Writing does not affect unrelated indices. -/
theorem KPage.get_set_ne {n : Nat} (p : KPage n) (i j : Fin n) (v : UInt8) (h : i ≠ j) :
    (p.page_set j v).page_get i = p.page_get i :=
  KPage_get_set_ne p i j v h

/-- Writing the current value at `i` leaves the byte contents unchanged. -/
theorem KPage.set_get_toList {n : Nat} (p : KPage n) (i : Fin n) :
    (p.page_set i (p.page_get i)).toList = p.toList :=
  KPage_set_get_toList p i

/-- `KPage.BytesLike` denotation: well-formed tree spells `toList`. -/
instance : BytesLike (KPage n) where
  denote p bs := p.toList = bs

instance : BytesLike.Functional (KPage n) where
  functional _ _ _ h₁ h₂ := h₁.symm.trans h₂

instance : BytesLike.Total (KPage n) where
  total p := ⟨p.toList, rfl⟩

instance : BytesLike.BytesToList (KPage n) where
  toByteList p := p.toList
  sound _ := rfl

/-- `LawfulPageLike` instance for `KPage`. -/
instance (n : Nat) : LawfulPageLike (KPage n) n where
  get_set := KPage.get_set
  get_set_ne p i j v h := KPage.get_set_ne p i j v h
  set_get_toList p bs hbs i := by
    simp only [BytesLike.denote] at *
    rw [KPage.set_get_toList]; exact hbs

/-! ## PageColl: collection theorems -/

/-- A `PageColl` from a list recovers the list. -/
theorem PageColl.toList_ofList {n : Nat} (pages : List (KPage n)) :
    (KTokens.ofList pages).toList = pages :=
  KTokens.toList_ofList pages

/-- Size of a `PageColl` equals the number of pages. -/
theorem PageColl.size_ofList {n : Nat} (pages : List (KPage n)) :
    (KTokens.ofList pages).size = pages.length := by
  rw [KTokens.size_eq, KTokens.toList_ofList]

/-! ## FramedKBytes: frame theorems -/

/-- The logical length of a framed bytes is the original byte count. -/
@[simp]
theorem FramedKBytes.logicalLen_frame (b : KBytes) (hb : b.wf = true) (n : Nat) (hn : 0 < n) :
    (KBytes.frame b hb n hn).logicalLen = b.len :=
  rfl

/-- Capacity bound: the logical length ≤ pages' capacity. -/
theorem FramedKBytes.capacity_bound (b : KBytes) (hb : b.wf = true) (n : Nat) (hn : 0 < n) :
    b.len ≤ (KBytes.frame b hb n hn).pages.size * n :=
  (KBytes.frame b hb n hn).logicalLen_le

/-- The number of pages equals the ceiling of `b.len / n`. -/
theorem FramedKBytes.size_frame (b : KBytes) (hb : b.wf = true) (n : Nat) (hn : 0 < n) :
    (KBytes.frame b hb n hn).pages.size = (b.len + n - 1) / n := by
  simp only [KBytes.frame, KTokens.size_eq, KTokens.toList_ofList]
  by_cases htail : b.len % n = 0
  · simp only [htail, ↓reduceDIte]
    rw [frameFullAux_length b hb n hn (b.len / n) 0 (by simp; exact Nat.div_mul_le_self _ _)]
    -- b.len / n = (b.len + n - 1) / n when n ∣ b.len
    have hmod := Nat.div_add_mod b.len n
    omega
  · simp only [htail, ↓reduceDIte, List.length_append, List.length_singleton]
    rw [frameFullAux_length b hb n hn (b.len / n) 0 (by simp; exact Nat.div_mul_le_self _ _)]
    -- b.len / n + 1 = (b.len + n - 1) / n when b.len % n ≠ 0
    have hlt : b.len % n < n := Nat.mod_lt b.len hn
    have hmod := Nat.div_add_mod b.len n
    omega

/-- For exact alignment (`n ∣ b.len`), the capacity equals the logical length. -/
theorem FramedKBytes.exact_aligned (b : KBytes) (hb : b.wf = true) (n : Nat) (hn : 0 < n)
    (hdvd : n ∣ b.len) :
    (KBytes.frame b hb n hn).pages.size * n = b.len := by
  rw [size_frame]
  obtain ⟨k, hk⟩ := hdvd
  subst hk
  cases k with
  | zero => simp
  | succ k =>
    rw [show n * (k + 1) + n - 1 = n + n * k + (n - 1) by omega]
    rw [Nat.add_div_right _ hn, Nat.div_eq_of_lt (by omega)]
    simp; ring

/-- Index law for full pages: page `i` (0-indexed) holds bytes `i*n` through `(i+1)*n - 1`. -/
theorem FramedKBytes.full_page_index (b : KBytes) (hb : b.wf = true) (n : Nat) (hn : 0 < n)
    (i : Nat) (hi : i < b.len / n) :
    ∃ h : i < (KBytes.frame b hb n hn).pages.size,
    ((KBytes.frame b hb n hn).pages.toList[i]'(by
        rw [KTokens.size_eq] at h; exact h)).toList =
      (b.toList.drop (i * n)).take n := by
  simp only [KBytes.frame, KTokens.toList_ofList, KTokens.size_eq, KTokens.toList_ofList]
  by_cases htail : b.len % n = 0
  · simp only [htail, ↓reduceDIte]
    have hlen : (KBytes.frameFullAux b hb n hn (b.len / n) 0).length = b.len / n :=
      frameFullAux_length b hb n hn (b.len / n) 0 (by simp; exact Nat.div_mul_le_self _ _)
    exact ⟨by omega, by
      rw [frameFullAux_get b hb hn (b.len / n) 0 i hi (by simp; exact Nat.div_mul_le_self _ _)
            (by omega)]
      simp⟩
  · simp only [htail, ↓reduceDIte]
    have hlen : (KBytes.frameFullAux b hb n hn (b.len / n) 0).length = b.len / n :=
      frameFullAux_length b hb n hn (b.len / n) 0 (by simp; exact Nat.div_mul_le_self _ _)
    have hlt_total : i < (KBytes.frameFullAux b hb n hn (b.len / n) 0 ++ [_]).length := by
      simp [hlen]; omega
    exact ⟨by simp [hlen]; omega, by
      rw [List.getElem_append_left (by simp [hlen]; omega)]
      rw [frameFullAux_get b hb hn (b.len / n) 0 i hi (by simp; exact Nat.div_mul_le_self _ _)
            (by simp [hlen])]
      simp⟩

/-- Round-trip: joining all pages and taking the first `b.len` bytes recovers `b.toList`. -/
theorem FramedKBytes.round_trip (b : KBytes) (hb : b.wf = true) (n : Nat) (hn : 0 < n) :
    ((KBytes.frame b hb n hn).pages.toList.map KPage.toList).join.take
        (KBytes.frame b hb n hn).logicalLen =
      b.toList := by
  simp only [KBytes.frame, logicalLen_frame, KTokens.toList_ofList]
  by_cases htail : b.len % n = 0
  · -- Exact alignment: fullList covers all of b
    simp only [htail, ↓reduceDIte]
    rw [frameFullAux_join b hb n hn (b.len / n) 0 (by simp; exact Nat.div_mul_le_self _ _)]
    simp only [List.drop_zero]
    -- take b.len of (b.toList.take (numFull * n)) where numFull * n = b.len
    have hmod := Nat.div_add_mod b.len n
    have hbl : b.len / n * n = b.len := by omega
    have hlen : b.toList.length = b.len := KBytes.length_toList b hb
    rw [hbl, List.take_of_length_le (by rw [List.length_take, hlen]; omega),
        List.take_of_length_le (by rw [hlen])]
  · -- Partial last page
    simp only [htail, ↓reduceDIte]
    rw [List.map_append, List.map_singleton, List.join_append, List.join_singleton]
    rw [frameFullAux_join b hb n hn (b.len / n) 0 (by simp; exact Nat.div_mul_le_self _ _)]
    simp only [List.drop_zero]
    -- Last page: (b.slice (numFull*n) tailLen ++ zeros (n - tailLen)).toList
    -- = (b.toList.drop (numFull*n)).take tailLen ++ List.replicate (n-tailLen) 0
    have hmod := Nat.div_add_mod b.len n
    have htlt : b.len % n < n := Nat.mod_lt b.len hn
    set numFull := b.len / n
    set tailLen := b.len % n
    have h_eq : numFull * n + tailLen = b.len := by omega
    have hlen : b.toList.length = b.len := KBytes.length_toList b hb
    rw [KBytes.toList_append,
        KBytes.toList_slice b (numFull * n) tailLen hb (by omega),
        toList_zeros_eq]
    -- Goal: (b.toList.take (numFull*n) ++ ((b.toList.drop (numFull*n)).take tailLen
    --        ++ replicate (n-tailLen) 0)).take b.len = b.toList
    -- Rearrange A ++ (B ++ C) → (A ++ B) ++ C, then apply ← take_add
    rw [← List.append_assoc, ← take_add b.toList (numFull * n) tailLen]
    -- Goal: (b.toList.take (numFull*n + tailLen) ++ replicate (n-tailLen) 0).take b.len = b.toList
    rw [List.take_append_of_le_length (by
          rw [List.length_take, hlen]; omega)]
    -- Goal: (b.toList.take (numFull*n + tailLen)).take b.len = b.toList
    rw [h_eq, List.take_of_length_le (by rw [List.length_take, hlen]; omega),
        List.take_of_length_le (by rw [hlen])]

/-- Padding zero: bytes beyond `logicalLen % n` on the last page are 0x00. -/
theorem FramedKBytes.padding_zero (b : KBytes) (hb : b.wf = true) (n : Nat) (hn : 0 < n)
    (htail : b.len % n ≠ 0) :
    let f := KBytes.frame b hb n hn
    let lastIdx := f.pages.size - 1
    ∃ (h : lastIdx < f.pages.size),
    let lastPage := (f.pages.toList[lastIdx]'(by rw [KTokens.size_eq] at h; exact h))
    lastPage.toList.drop (b.len % n) = List.replicate (n - b.len % n) (0 : UInt8) := by
  simp only [KBytes.frame, KTokens.toList_ofList, KTokens.size_eq, htail, ↓reduceDIte]
  have hlen : (KBytes.frameFullAux b hb n hn (b.len / n) 0).length = b.len / n :=
    frameFullAux_length b hb n hn (b.len / n) 0 (by simp; exact Nat.div_mul_le_self _ _)
  set numFull := b.len / n
  set tailLen := b.len % n
  have htlt : tailLen < n := Nat.mod_lt b.len hn
  -- pageList = fullList ++ [lastPage], lastIdx = numFull
  have h_size : (KBytes.frameFullAux b hb n hn numFull 0 ++ [_]).length = numFull + 1 := by
    simp [hlen]
  refine ⟨by omega, ?_⟩
  simp only [h_size]
  rw [List.getElem_append_right (by simp [hlen])]
  simp only [hlen, Nat.add_sub_cancel, List.getElem_cons_zero]
  -- lastPage.toList = tailSlice.toList ++ zeros.toList
  rw [KBytes.toList_append,
      KBytes.toList_slice b (numFull * n) tailLen hb (by
        have := Nat.div_add_mod b.len n; omega),
      toList_zeros_eq]
  -- drop tailLen of (take tailLen ++ replicate (n-tailLen) 0) = replicate (n-tailLen) 0
  have hlen_tail : ((b.toList.drop (numFull * n)).take tailLen).length = tailLen := by
    rw [List.length_take, List.length_drop]
    have hbl : b.toList.length = b.len := KBytes.length_toList b hb
    rw [hbl]
    have hmod := Nat.div_add_mod b.len n
    omega
  rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega)]
  simp

end Silmaril
