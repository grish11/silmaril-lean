module

import Silmaril.Prelude.Page.Thms
import Silmaril.Prelude.Page.BytesLikeAdapter

/-! # `PageLike` type tests and boundary examples

This file checks that all instances and theorems compile.
It is not part of the library API; import `Page.Thms` for normal use.
-/

open Silmaril PageLike

section InstanceChecks

-- `Fin n → UInt8` instances
example : PageLike (Fin 8 → UInt8) 8 := inferInstance
example : PageLike.GetSetSame (Fin 8 → UInt8) 8 := inferInstance
example : PageLike.GetSetOther (Fin 8 → UInt8) 8 := inferInstance
example : PageLike.SetToList (Fin 8 → UInt8) 8 := inferInstance

-- Sized list instances
example : PageLike (SizedList 8) 8 := inferInstance
example : PageLike.GetSetSame (SizedList 8) 8 := inferInstance
example : PageLike.GetSetOther (SizedList 8) 8 := inferInstance
example : PageLike.SetToList (SizedList 8) 8 := inferInstance

-- KBytes page instances
example : PageLike (KBytesPage 8) 8 := inferInstance
example : PageLike.GetSetSame (KBytesPage 8) 8 := inferInstance
example : PageLike.GetSetOther (KBytesPage 8) 8 := inferInstance

-- BytesLike instances
example : BytesLike (Fin 8 → UInt8) := inferInstance
example : BytesLike.Functional (Fin 8 → UInt8) := inferInstance
example : BytesLike.Total (Fin 8 → UInt8) := inferInstance
example : BytesLike.BytesToList (Fin 8 → UInt8) := inferInstance

end InstanceChecks

section BoundaryExamples

-- n = 0: empty page; toList has length 0
example (f : Fin 0 → UInt8) : (toList f).length = 0 :=
  length_toList f

-- n = 1: single-byte page; toList has length 1
example (f : Fin 1 → UInt8) : (toList f).length = 1 :=
  length_toList f

-- Zeros pages have length n
example (n : Nat) : (toList (SizedList.zeros n)).length = n :=
  length_toList (SizedList.zeros n)

example (n : Nat) : (toList (KBytesPage.zeros n)).length = n :=
  length_toList (KBytesPage.zeros n)

-- GetSetSame on SizedList: write 0xFF to position 0, read it back
example :
    get (set (SizedList.zeros 4) ⟨0, by norm_num⟩ 0xFF) ⟨0, by norm_num⟩ = 0xFF :=
  get_set_same _ _ _

-- GetSetOther on SizedList: writing at position 0 leaves position 1 unchanged
example :
    get (set (SizedList.zeros 4) ⟨0, by norm_num⟩ 0xFF) ⟨1, by norm_num⟩
    = get (SizedList.zeros 4) ⟨1, by norm_num⟩ :=
  get_set_other _ ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ _ (by decide)

-- Semantic equivalence equals toList equality
example (p q : SizedList 4) :
    Equiv p q ↔ toList p = toList q :=
  equiv_iff_toList_eq

-- SetToList on SizedList: set updates the model list correctly
example (p : SizedList 4) (b : UInt8) :
    toList (set p ⟨2, by norm_num⟩ b) = (toList p).set 2 b :=
  set_toList p ⟨2, by norm_num⟩ b

end BoundaryExamples
