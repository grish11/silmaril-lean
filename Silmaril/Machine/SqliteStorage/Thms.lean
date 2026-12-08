module

import Silmaril.Machine.SqliteStorage.Defs

/-! # Logical sparse storage: theorems

Transport under injective key renaming (lookup and update commute on the image, with an
explicit off-image frame premise), read/write/delete laws, frame preservation, finite
support, and pointwise handler monotonicity (simulation).
-/

@[expose] public section

namespace Silmaril.Machine.SqliteStorage

universe u v

/-! ## Read / write / delete -/

section ReadWrite

variable {K : Type u} {V : Type v} [DecidableEq K]

@[simp]
theorem read_write_eq (s : SparseState K V) (k : K) (v : V) :
    (s.write k v) k = some v := by
  simp [SparseState.write]

theorem read_write_ne (s : SparseState K V) {k k' : K} (v : V) (h : k' ≠ k) :
    (s.write k v) k' = s k' := by
  simp [SparseState.write, h]

@[simp]
theorem read_delete_eq (s : SparseState K V) (k : K) :
    (s.delete k) k = none := by
  simp [SparseState.delete]

theorem read_delete_ne (s : SparseState K V) {k k' : K} (h : k' ≠ k) :
    (s.delete k) k' = s k' := by
  simp [SparseState.delete, h]

@[simp]
theorem read_empty (k : K) :
    (SparseState.empty : SparseState K V) k = none := rfl

/-- Writing the same key twice keeps only the last value. -/
theorem write_write (s : SparseState K V) (k : K) (v₁ v₂ : V) :
    (s.write k v₁).write k v₂ = s.write k v₂ := by
  funext k'
  simp only [SparseState.write]
  split <;> rfl

/-- Deleting after writing at the same key yields delete. -/
theorem delete_write (s : SparseState K V) (k : K) (v : V) :
    (s.write k v).delete k = s.delete k := by
  funext k'
  simp only [SparseState.write, SparseState.delete]
  split <;> rfl

end ReadWrite

/-! ## Frame -/

section FrameThms

variable {K : Type u} {V : Type v} [DecidableEq K]

/-- Writing at `k` preserves every other key. -/
theorem frame_write (s : SparseState K V) (k : K) (v : V) :
    Frame s (s.write k v) (· = k) :=
  fun _ hk => (read_write_ne s v hk).symm

/-- Deleting `k` preserves every other key. -/
theorem frame_delete (s : SparseState K V) (k : K) :
    Frame s (s.delete k) (· = k) :=
  fun _ hk => (read_delete_ne s hk).symm

end FrameThms

/-! ## Transport under injective key renaming -/

section Transport

variable {K₁ : Type u} {K₂ : Type u} {V : Type v}

/-- Pullback commutes definitionally with read. -/
theorem pullback_read (f : K₁ → K₂) (s : SparseState K₂ V) (k : K₁) :
    (s.pullback f) k = s (f k) := rfl

/-- Write on the image of `f` commutes with pullback when `f` is injective. -/
theorem write_pullback [DecidableEq K₁] [DecidableEq K₂]
    {f : K₁ → K₂} (hf : Function.Injective f) (s : SparseState K₂ V) (k : K₁) (v : V) :
    (s.write (f k) v).pullback f = (s.pullback f).write k v := by
  funext k'
  simp only [SparseState.pullback, SparseState.write]
  by_cases h : k' = k
  · subst h; simp
  · have hne : f k' ≠ f k := fun heq => h (hf heq)
    simp [h, hne]

/-- Delete on the image of `f` commutes with pullback when `f` is injective. -/
theorem delete_pullback [DecidableEq K₁] [DecidableEq K₂]
    {f : K₁ → K₂} (hf : Function.Injective f) (s : SparseState K₂ V) (k : K₁) :
    (s.delete (f k)).pullback f = (s.pullback f).delete k := by
  funext k'
  simp only [SparseState.pullback, SparseState.delete]
  by_cases h : k' = k
  · subst h; simp
  · have hne : f k' ≠ f k := fun heq => h (hf heq)
    simp [h, hne]

/-- Writing at a key outside the image of `f` does not affect the pullback
(off-image frame). -/
theorem pullback_write_off_image [DecidableEq K₂]
    (f : K₁ → K₂) (s : SparseState K₂ V) (k₂ : K₂) (v : V)
    (hk : ∀ (k₁ : K₁), f k₁ ≠ k₂) :
    (s.write k₂ v).pullback f = s.pullback f := by
  funext k'
  simp [SparseState.pullback, SparseState.write, hk k']

/-- Deleting at a key outside the image of `f` does not affect the pullback. -/
theorem pullback_delete_off_image [DecidableEq K₂]
    (f : K₁ → K₂) (s : SparseState K₂ V) (k₂ : K₂)
    (hk : ∀ (k₁ : K₁), f k₁ ≠ k₂) :
    (s.delete k₂).pullback f = s.pullback f := by
  funext k'
  simp [SparseState.pullback, SparseState.delete, hk k']

end Transport

/-! ## Finite support -/

section FiniteSupportThms

variable {K : Type u} {V : Type v}

/-- The empty state has finite support. -/
theorem empty_finite_support : SparseState.FiniteSupport (SparseState.empty : SparseState K V) :=
  ⟨[], fun _ h => absurd rfl h⟩

/-- Writing preserves finite support. -/
theorem write_finite_support [DecidableEq K] {s : SparseState K V} {k : K} {v : V}
    (hs : s.FiniteSupport) : (s.write k v).FiniteSupport := by
  obtain ⟨keys, hkeys⟩ := hs
  refine ⟨k :: keys, fun k' hk' => ?_⟩
  by_cases h : k' = k
  · exact h ▸ List.mem_cons_self k keys
  · have heq : (s.write k v) k' = s k' := read_write_ne s v h
    rw [heq] at hk'
    exact List.mem_cons_of_mem k (hkeys k' hk')

/-- Deleting preserves finite support. -/
theorem delete_finite_support [DecidableEq K] {s : SparseState K V} {k : K}
    (hs : s.FiniteSupport) : (s.delete k).FiniteSupport := by
  obtain ⟨keys, hkeys⟩ := hs
  exact ⟨keys, fun k' hk' => by
    by_cases h : k' = k
    · subst h; simp [SparseState.delete] at hk'
    · have heq : (s.delete k) k' = s k' := read_delete_ne s h
      rw [heq] at hk'
      exact hkeys k' hk'⟩

end FiniteSupportThms

/-! ## Pointwise handler monotonicity

Sparse states do not form a useful lattice under key-dropping. If `s₂` is `s₁` with one
key removed, then `s₁ k = some v` while `s₂ k = none`—an observable change, not a
refinement. The right notion is *simulation*: two handlers agree when their observable
outputs match on matching inputs. The theorem below states this pointwise: when
the pre-states agree on the key an operation touches, the results match and the
post-states agree on that key. This is handler monotonicity over the discrete refinement
of individual observations, which suffices for a later VDBE correctness model. -/

section Monotonicity

variable {K : Type u} {V : Type v} [DecidableEq K]

/-- Pointwise handler monotonicity: if two pre-states agree on the touched key, the
results match and the post-states agree on that key. -/
theorem eval_pointwise_monotone (op : StoreOp K V) (s₁ s₂ : SparseState K V)
    (h : s₁ op.touchedKey = s₂ op.touchedKey) :
    (op.eval s₁).2 = (op.eval s₂).2 ∧
      (op.eval s₁).1 op.touchedKey = (op.eval s₂).1 op.touchedKey := by
  match op with
  | .read k => exact ⟨h, h⟩
  | .write k v =>
    refine ⟨rfl, ?_⟩
    show (s₁.write k v) k = (s₂.write k v) k
    simp [SparseState.write]
  | .delete k =>
    refine ⟨h, ?_⟩
    show (s₁.delete k) k = (s₂.delete k) k
    simp [SparseState.delete]

end Monotonicity

/-! ## Checked read/write examples -/

section Examples

/-- Write to key 42, then read it back: the written value is returned. -/
example : (SparseState.empty.write 42 (BinTree.leaf "hello") :
    NatBTreeState String) 42 = some (.leaf "hello") := by
  simp [SparseState.empty, SparseState.write]

/-- Write to key 42, read a different key 7: the original `none` is preserved. -/
example : (SparseState.empty.write 42 (BinTree.leaf "hello") :
    NatBTreeState String) 7 = none := by
  simp [SparseState.empty, SparseState.write]

/-- Write then delete: the key reads as `none`. -/
example : ((SparseState.empty.write 42 (BinTree.leaf "hello")).delete 42 :
    NatBTreeState String) 42 = none := by
  simp [SparseState.empty, SparseState.write, SparseState.delete]

end Examples

end Silmaril.Machine.SqliteStorage
