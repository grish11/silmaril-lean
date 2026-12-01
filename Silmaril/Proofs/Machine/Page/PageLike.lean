module

public import Silmaril.Machine.Page.Thms
public import Silmaril.Prelude.Page.Defs

/-! # `PageLike` instance and proofs for compressed kernel pages

## Contents

Typeclass instance `PageLike (Page h) (2^h)` backed by `readFin`/`updateFin`,
together with all three lawful policies:

- `GetSetSame (Page h) (2^h)` — read-after-write at the same position.
- `GetSetOther (Page h) (2^h)` — read-after-write at a different position.
- `SetToList (Page h) (2^h)` — `toList` after `set` updates exactly one element.

Multi-level descent API:

- `Page.subpage p i` — extract the `i`-th `Page h` subpage from `Page (h + k)`.
  Navigates `k` levels, left/right per bit of `i`.  Uniform fast path: a uniform
  page yields a uniform subpage without splitting.
- `subpage_read` — the byte at `j` in subpage `i` equals byte `i.val * 2^h + j`
  in the parent page (semantic round-trip / index-agreement theorem).
- `subpage_uniform` — `(.uniform b).subpage i = .uniform b`.
- `subpage_nodeCount_uniform` — O(1) node cost for uniform subpages.

These are the implementation details.  The public header
`Silmaril.Machine.Page.PageLike` re-exports everything.
-/

@[expose] public section

namespace Silmaril.Proofs.Machine.Page

open Silmaril Silmaril.Machine.Page

/-! ## Arithmetic helpers -/

/-- `2^(h + k) = 2^k * 2^h`. -/
private lemma pow_hk (h k : Nat) : 2 ^ (h + k) = 2 ^ k * 2 ^ h := by ring

/-- Upper bound for a left-half byte index:
    `i < 2^k` and `j < 2^h` imply `i * 2^h + j < 2^(h + k)`. -/
private lemma index_lt_of_left {k h i j : Nat}
    (hi : i < 2 ^ k) (hj : j < 2 ^ h) : i * 2 ^ h + j < 2 ^ (h + k) := by
  rw [pow_hk]
  calc i * 2 ^ h + j
      < i * 2 ^ h + 2 ^ h    := Nat.add_lt_add_left hj _
    _ = (i + 1) * 2 ^ h      := by ring
    _ ≤ 2 ^ k * 2 ^ h        := Nat.mul_le_mul_right _ hi

/-- `2^k ≤ i < 2^(k+1)` implies `i - 2^k < 2^k`. -/
private lemma sub_lt_of_right {k i : Nat}
    (hge : 2 ^ k ≤ i) (hlt : i < 2 ^ (k + 1)) : i - 2 ^ k < 2 ^ k := by
  have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
  omega

/-- Right-half index adjustment:
    `(i - 2^k) * 2^h + j + 2^(h+k) = i * 2^h + j` when `2^k ≤ i`. -/
private lemma right_index_eq {k h i : Nat} (hge : 2 ^ k ≤ i) (j : Nat) :
    (i - 2 ^ k) * 2 ^ h + j + 2 ^ (h + k) = i * 2 ^ h + j := by
  have hpow : 2 ^ (h + k) = 2 ^ k * 2 ^ h := pow_hk h k
  have hfold : (i - 2 ^ k) * 2 ^ h + 2 ^ k * 2 ^ h = i * 2 ^ h := by
    conv_lhs => rw [← Nat.add_mul]
    rw [Nat.sub_add_cancel hge]
  omega

/-! ## `PageLike (Page h) (2^h)` instance -/

/-- A compressed kernel page is a fixed-width byte page of exactly `2^h` bytes.

`get p i = p.readFin i` and `set p i b = p.updateFin i b`. -/
instance instPageLike (h : Nat) : PageLike (Page h) (2 ^ h) where
  get p i := p.readFin i
  set p i b := p.updateFin i b

/-! ## Law instances -/

/-- Get-after-set at the same index returns the written byte.
Proof: `read_update_eq` from `Machine.Page.Thms`. -/
instance instGetSetSamePage (h : Nat) : PageLike.GetSetSame (Page h) (2 ^ h) where
  get_set_same p i b := read_update_eq p i.val i.isLt b

/-- Get-after-set at a different index is unaffected.
Proof: `read_update_ne` from `Machine.Page.Thms`. -/
instance instGetSetOtherPage (h : Nat) : PageLike.GetSetOther (Page h) (2 ^ h) where
  get_set_other p i j b hij :=
    read_update_ne p i.val j.val i.isLt j.isLt (fun heq => hij (Fin.ext heq)) b

/-- `toList (set p i b) = (toList p).set i.val b` for any `Page h`.

Proof: same reduction as `setToList_aux` in `Prelude.Page.Thms`:
`List.ext_getElem` reduces to pointwise equality, split on
whether the query position equals the write position. -/
instance instSetToListPage (h : Nat) : PageLike.SetToList (Page h) (2 ^ h) where
  set_toList p i b := by
    simp only [PageLike.toList]
    apply List.ext_getElem (by simp [List.length_set])
    intro k hk _
    rw [List.getElem_ofFn]
    have hk' : k < 2 ^ h := by simpa [List.length_ofFn] using hk
    by_cases h : k = i.val
    · subst h
      rw [List.getElem_set_self]
      exact get_set_same p i b
    · rw [List.getElem_set_ne (fun heq => h heq.symm), List.getElem_ofFn]
      exact get_set_other p i ⟨k, hk'⟩ b (fun heq => h (congrArg Fin.val heq).symm)

/-! ## `Page.subpage`: multi-level descent -/

/-- Extract the `i`-th subpage of height `h` from a `Page (h + k)`.

The page `p : Page (h + k)` has `2^k` non-overlapping subpages of height `h`,
covering `2^h` consecutive bytes each.  `subpage p i` navigates `k` levels of
the tree, following the bit-pattern of `i` at each level.

**Uniform fast path**: `(.uniform b).subpage i = .uniform b` holds because
`Page.left`/`Page.right` of a uniform page return a uniform page of the same
byte, without splitting. -/
def Page.subpage {h : Nat} : ∀ {k : Nat}, Page (h + k) → Fin (2 ^ k) → Page h
  | 0,     p, _  => p
  | k + 1, p, i  =>
    if hlt : i.val < 2 ^ k then
      p.left.subpage ⟨i.val, hlt⟩
    else
      have hge  : 2 ^ k ≤ i.val     := Nat.le_of_not_lt hlt
      have hsub : i.val - 2 ^ k < 2 ^ k := sub_lt_of_right hge i.isLt
      p.right.subpage ⟨i.val - 2 ^ k, hsub⟩

/-! ## Semantic round-trip -/

/-- **Semantic round-trip** for `Page.subpage`.

The byte at position `j` in subpage `i` equals the byte at the global position
`i.val * 2^h + j` in the parent page.

```
(p.subpage i).read j = p.read (i.val * 2^h + j)
```

This is the index-agreement theorem: multi-level descent is consistent with
direct byte-level addressing.

Proof: induction on `k`, using `read_left` / `read_right` at each level. -/
theorem subpage_read {h : Nat} :
    ∀ {k : Nat} (p : Page (h + k)) (i : Fin (2 ^ k)) (j : Nat), j < 2 ^ h →
    (p.subpage i).read j = p.read (i.val * 2 ^ h + j) := by
  intro k
  induction k with
  | zero =>
    intro p i j _
    have : i.val = 0 := by omega
    simp [Page.subpage, this]
  | succ k ih =>
    intro p i j hj
    simp only [Page.subpage]
    split_ifs with hlt
    · -- i.val < 2^k: descend into the left half
      -- IH: (p.left.subpage ⟨i.val, hlt⟩).read j = p.left.read (i.val * 2^h + j)
      rw [ih p.left ⟨i.val, hlt⟩ j hj]
      -- p.left.read x = p.read x for x < 2^(h+k) (read_left)
      exact read_left p (i.val * 2 ^ h + j) (index_lt_of_left hlt hj)
    · -- i.val ≥ 2^k: descend into the right half
      have hge  : 2 ^ k ≤ i.val := Nat.le_of_not_lt hlt
      have hsub : i.val - 2 ^ k < 2 ^ k := sub_lt_of_right hge i.isLt
      -- IH: (p.right.subpage ⟨i-2^k, hsub⟩).read j = p.right.read ((i-2^k)*2^h + j)
      rw [ih p.right ⟨i.val - 2 ^ k, hsub⟩ j hj]
      -- Need: p.right.read ((i-2^k)*2^h + j) = p.read (i.val * 2^h + j)
      -- Key: (i-2^k)*2^h + j + 2^(h+k) = i*2^h + j   (right_index_eq)
      -- Then: p.right.read y = p.read (y + 2^(h+k))   (read_right applied to y+2^(h+k))
      have h_idx := right_index_eq hge j
      conv_rhs => rw [← h_idx]
      -- Goal: p.right.read ((i-2^k)*2^h + j) = p.read ((i-2^k)*2^h + j + 2^(h+k))
      rw [← read_right p ((i.val - 2 ^ k) * 2 ^ h + j + 2 ^ (h + k)) (Nat.le_add_left _ _)]
      -- Goal: p.right.read x = p.right.read (x + 2^(h+k) - 2^(h+k))
      simp [Nat.add_sub_cancel_right]

/-! ## Uniform fast path -/

/-- A uniform page yields uniform subpages at every index. -/
theorem subpage_uniform {h k : Nat} (b : UInt8) (i : Fin (2 ^ k)) :
    (Page.uniform b : Page (h + k)).subpage i = .uniform b := by
  induction k with
  | zero => simp [Page.subpage]
  | succ k ih =>
    simp only [Page.subpage]
    split_ifs with hlt
    · exact ih ⟨i.val, hlt⟩
    · have hge  : 2 ^ k ≤ i.val := Nat.le_of_not_lt hlt
      have hsub : i.val - 2 ^ k < 2 ^ k := sub_lt_of_right hge i.isLt
      exact ih ⟨i.val - 2 ^ k, hsub⟩

/-- A uniform page has nodeCount 1; each of its subpages is also uniform (nodeCount 1). -/
theorem subpage_nodeCount_uniform {h k : Nat} (b : UInt8) (i : Fin (2 ^ k)) :
    (Page.subpage (Page.uniform b : Page (h + k)) i).nodeCount = 1 := by
  rw [subpage_uniform]; rfl

end Silmaril.Proofs.Machine.Page
