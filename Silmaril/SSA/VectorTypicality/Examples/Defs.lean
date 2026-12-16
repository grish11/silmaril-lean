module

public import Silmaril.SSA.VectorTypicality.Defs

/-! Two retained allocations in Neel Krishnaswami's standard SSA. -/

@[expose] public section

namespace SSA.VectorTypicality

open Nom SepAlg Ref SSA.Std
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N]

/-- Allocate two cells and return a pointer to either one. -/
def two (m n : ℕ) (second : Bool) : Reg sig [] (.arr (.base .loc)) :=
  .op .alloc (.pop (S := sig) (.num m) .unit)
    (.op .alloc (.pop (S := sig) (.num n) .unit) (.app .stoup (if second then .var .z else .var (.s .z))))

/-- Parameter order follows the two logical roles, independently of
allocation order. The returned address always occupies the first slot. -/
noncomputable def cells (m n : ℕ) : Post N [] (.base .loc) where
  sat _ ys x := {u | ∃ y : N, ys = [x, y] ∧ Join (Heap.single (𝔸 := N) x (.num m)) (Heap.single y (.num n)) u}
  perm π _ _ _ _ := by
    rintro ⟨y, rfl, hj⟩
    have h := NomSepAlg.join_smul π hj
    rw [Heap.smul_single, Heap.smul_single] at h
    exact ⟨π y, rfl, h⟩

end SSA.VectorTypicality
