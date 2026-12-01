module

public import Silmaril.Prelude.Page.Defs
public import Silmaril.Prelude.Page.ListAdapter
public import Silmaril.Prelude.Page.KBytesAdapter

/-! # Page theorems header

Re-exports all page definitions and instances, and provides the `SetToList`
instances for `Fin n → UInt8` and `SizedList n`.

## `SetToList` summary

`SetToList P n` holds when `toList (set p i b) = (toList p).set i.val b`.

**Proof strategy**: `List.ext_getElem` reduces to pointwise equality.
Split on whether query position `k` equals write position `i.val`:

- **Same** (`k = i.val`): `List.getElem_set_self` gives `b` on the RHS;
  `GetSetSame` gives `b` on the LHS.
- **Different** (`k ≠ i.val`): `List.getElem_set_ne` leaves the RHS unchanged;
  `GetSetOther` leaves the LHS unchanged.

Both proofs rely on proof irrelevance for `Prop` to reconcile the bound proofs
arising from `subst` with those from `GetSetSame` / `GetSetOther`.
-/

@[expose] public section

namespace Silmaril

namespace PageLike

universe u

private theorem setToList_aux
    {P : Type u} {n : Nat} [PageLike P n] [GetSetSame P n] [GetSetOther P n]
    (p : P) (i : Fin n) (b : UInt8) :
    toList (set p i b) = (toList p).set i.val b := by
  simp only [toList]
  apply List.ext_getElem (by simp [List.length_set])
  intro k hk _
  rw [List.getElem_ofFn]
  have hk' : k < n := by simpa [List.length_ofFn] using hk
  by_cases h : k = i.val
  · subst h
    rw [List.getElem_set_self]
    exact get_set_same p i b
  · rw [List.getElem_set_ne (fun heq => h heq.symm), List.getElem_ofFn]
    exact get_set_other p i ⟨k, hk'⟩ b (fun heq => h (congrArg Fin.val heq).symm)

variable {n : Nat}

/-- `toList (set f i b)` matches `(toList f).set i.val b` for the function page. -/
instance : SetToList (Fin n → UInt8) n where
  set_toList f i b := setToList_aux f i b

/-- `toList (set p i b)` matches `(toList p).set i.val b` for the sized-list page. -/
instance : SetToList (SizedList n) n where
  set_toList p i b := setToList_aux p i b

end PageLike

end Silmaril
