module

public import Silmaril.Prelude.LayoutRep.Defs

public section

namespace Silmaril.Proofs.Prelude.LayoutRep

open Silmaril.LayoutRep

universe u
variable {T : Type u} {g : T → Layout} (M : Model T g)

theorem essential_meaningful {x : T} {i : Nat} (h : M.Essential x i) :
    M.meaningful x i = true := by
  obtain ⟨a, b, ha, hb, same, invalid⟩ := h
  apply Classical.byContradiction
  intro no
  apply invalid (M.padding_irrel ha hb ?_)
  intro j hj hm
  apply same
  intro eq
  subst j
  exact no (by simp [Model.meaningful, ← M.size_eq ha, hj, hm])

theorem essential_of_unique_at {x : T} {i : Nat} (hi : i < (g x).size)
    (unique : ∀ a b, M.valid x a → M.valid x b → a.data[i]? = b.data[i]?) :
    M.Essential x i := by
  obtain ⟨a, ha⟩ := M.nonempty x
  have h : i < a.size := (M.size_eq ha).symm ▸ hi
  let v : UInt8 := if a.data[i]? = some 0 then 1 else 0
  have ne : a.data[i]? ≠ some v := by
    unfold v
    split <;> simp_all
  refine ⟨a, ⟨a.data.set i v h⟩, ha, Array.size_set h, ?_, ?_⟩
  · intro j hj
    simp [Ne.symm hj]
  · intro valid
    apply ne
    simpa [Array.getElem?_set] using unique _ _ ha valid

theorem agree_all {a b : ByteArray} (hs : b.size = a.size)
    (h : Agree (fun _ => true) a b) : a = b := by
  apply ByteArray.ext
  apply Array.ext hs.symm
  intro i ha hb
  simpa [getElem?_pos a.data i ha, getElem?_pos b.data i hb] using h i ha rfl

theorem isPacked_noPadding [HasLayout T] [HasLayoutRep T] [HasPackedLayout T] [IsPacked T] :
    (layoutRep T).NoPadding := by
  have essential (x : T) (i : Nat) (hi : i < (layoutOf T).size) :
      (layoutRep T).Essential x i := by
    rw [IsPacked.layout_eq] at hi
    obtain ⟨hp, hall⟩ := HasPackedLayout.noPadding (T := T)
    obtain ⟨a, b, ha, hb, same, no⟩ := hp x i (by simp [Model.meaningful, hi, hall x i hi])
    exact ⟨a, b, (IsPacked.valid_iff x a).mpr ha, hb, same, fun h => no ((IsPacked.valid_iff x b).mp h)⟩
  constructor
  · intro x i hi
    exact essential x i (of_decide_eq_true (Bool.and_eq_true_iff.mp hi).1)
  · intro x i hi
    exact (Bool.and_eq_true_iff.mp (essential_meaningful _ (essential x i hi))).2

end Silmaril.Proofs.Prelude.LayoutRep
