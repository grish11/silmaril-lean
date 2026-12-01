module

public import Silmaril.Prelude.Page.Defs
public import Silmaril.Prelude.Page.ListAdapter
public import Silmaril.Prelude.Page.KBytesAdapter

/-! # Page theorems header

Re-exports all page definitions and instances, and provides the `SetToList`
instances for `Fin n → UInt8` and `SizedList n`.

## `SetToList` summary

`SetToList P n` holds when `toList (set p i b) = (toList p).set i.val b`.
It follows from `GetSetSame` and `GetSetOther` together, via `List.ext_getElem`.
-/

@[expose] public section

namespace Silmaril

namespace PageLike

/-- `toList (set f i b)` matches `(toList f).set i.val b` for the function page.

Proof: at position `i` both sides give `b` (by `GetSetSame` and `List.getElem_set_self`);
at other positions `k` both sides give `f ⟨k, hk⟩`
(by `GetSetOther` and `List.getElem_set_ne`). -/
instance : SetToList (Fin n → UInt8) n where
  set_toList f i b := by
    apply List.ext_getElem (by simp [List.length_set])
    intro k hk _
    simp only [toList, List.getElem_ofFn]
    by_cases h : k = i.val
    · subst h
      rw [List.getElem_set_self]
      exact get_set_same f i b
    · have hk' : k < n := by simpa using hk
      rw [List.getElem_set_ne (fun heq => h heq), List.getElem_ofFn]
      exact get_set_other f i ⟨k, hk'⟩ b (fun heq => h (congrArg Fin.val heq))

/-- `toList (set p i b)` matches `(toList p).set i.val b` for the sized-list page.

Proof: by `List.ext_getElem`; at position `i` use `List.getElem_set_self` (both sides `b`);
at other positions `List.getElem_set_ne` (both sides the original byte). -/
instance : SetToList (SizedList n) n where
  set_toList p i b := by
    apply List.ext_getElem (by simp [List.length_set])
    intro k hk _
    simp only [toList, instSizedList, List.getElem_ofFn]
    by_cases h : k = i.val
    · subst h
      rw [List.getElem_set_self]
      exact get_set_same p i b
    · have hk' : k < n := by simpa using hk
      rw [List.getElem_set_ne (fun heq => h heq), List.getElem_ofFn]
      exact get_set_other p i ⟨k, hk'⟩ b (fun heq => h (congrArg Fin.val heq))

end PageLike

end Silmaril
