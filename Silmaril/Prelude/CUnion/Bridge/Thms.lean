module

public import Silmaril.Prelude.CUnion.Bridge.Defs

/-! # Reconstruction and the byte policy of a chosen constructor -/

public section
namespace Silmaril.CUnion.Arms

variable {T : Type} {n : Nat} {variant : T → Fin n} (a : Arms variant)

theorem variant_put (i : Fin n) (v : a.Fields i) : variant (a.put i v) = i :=
  congrArg Sigma.fst (a.get_put i v)

theorem split_injective : Function.Injective a.split := by
  intro x y h
  exact (a.put_get x).symm.trans ((congrArg (fun z => a.put z.1 z.2) h).trans (a.put_get y))

@[simp] theorem get?_put (i : Fin n) (v : a.Fields i) : a.get? i (a.put i v) = some v := by
  unfold get? split
  rw [a.get_put]
  simp

theorem get?_eq_some_iff (i : Fin n) (x : T) (v : a.Fields i) :
    a.get? i x = some v ↔ a.put i v = x := by
  by_cases h : variant x = i
  · subst i; simp [get?, split, ← a.split_injective.eq_iff, a.get_put, eq_comm]
  · exact iff_of_false (by simp [get?, split, h]) (fun e => h (e ▸ a.variant_put i v))

variable {inner : CLayout.Layout n} (p : a.Policies inner) (i : Fin n) (v : a.Fields i)

@[simp] theorem valid_put (b : ByteArray) :
    (a.active p).valid (a.put i v) b ↔ (p i).valid v b :=
  Iff.of_eq (congrArg (fun z : Sigma a.Fields => (p z.1).valid z.2 b) (a.get_put i v))

@[simp] theorem meaningful_put (k : Nat) :
    (a.active p).meaningful (a.put i v) k = (p i).meaningful v k :=
  congrArg (fun z : Sigma a.Fields => (p z.1).meaningful z.2 k) (a.get_put i v)

@[simp] theorem encode_put (s : ∀ j, LayoutRep.Selector (p j)) :
    (a.selector p s).encode (a.put i v) = (s i).encode v :=
  congrArg (fun z => (s z.1).encode z.2) (a.get_put i v)

end Silmaril.CUnion.Arms
