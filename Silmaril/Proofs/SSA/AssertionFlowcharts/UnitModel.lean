module

public import Silmaril.SSA.AssertionFlowcharts.UnitAction.Defs

public section

namespace Silmaril.SSA.AssertionFlowcharts.UnitAction.Proofs

open _root_.SSA Nom Ref SepAlg

theorem step (i : World) (w : i.State) :
    i.model.mach.step ⟨.tick, .unit⟩ w = some {Res.mk ∅ (PUnit.unit, w)} := by
  obtain ⟨O, he, ne, post⟩ := i.valid .tick .unit .unit emp rfl w w (join_comm (join_emp w))
  have unique (o) (ho : o ∈ O) : o = Res.mk ∅ (PUnit.unit, w) := by
    obtain ⟨B, x, a, w', rfl, hd, hj, ha, _⟩ := post o ho
    change a = emp at ha
    subst a
    have : w' = w := join_func hj (join_comm (join_emp w))
    subst w'
    change Res.mk B (PUnit.unit, w) = _
    apply Res.mk_congr
    intro z hz
    rw [supp_prod, Std.supp_punit, Finset.empty_union] at hz
    exact iff_of_false (fun hb => Finset.disjoint_left.mp hd hb (Finset.mem_union_right _ hz))
      (by simp)
  obtain ⟨o, ho⟩ := Set.nonempty_iff_ne_empty.mpr ne
  rw [he]
  congr 1
  exact Set.Subset.antisymm unique (Set.singleton_subset_iff.mpr (unique o ho ▸ ho))

theorem readOnly (i : World) : i.model.ReadOnly .tick := by
  intro a w O h
  exact ⟨.unit, Option.some.inj (h.symm.trans (step i w))⟩

theorem deterministic (i : World) : i.model.Deterministic .tick := by
  intro a w O h x hx y hy
  obtain ⟨_, rfl⟩ := readOnly i a w O h
  exact hx.trans hy.symm

theorem equivariant : machine.Equivariant := by
  rintro π ⟨f, u⟩ w
  cases f with
  | tick =>
    have h : ({Res.mk ∅ (PUnit.unit, π • w)} : Set (Res ℕ (PUnit × Heap ℕ))) =
        (π • ·) '' {Res.mk ∅ (PUnit.unit, w)} := by
      simp only [Set.image_singleton, Res.smul_mk, Finset.map_empty]
      rfl
    exact congrArg some h
  | choose => exact Std.equivariant π ⟨.ch, .unit⟩ w

private theorem supp_state {X : Type} [Nominal ℕ X] (a : X) (h : supp (𝔸 := ℕ) a = ∅)
    (w : Heap ℕ) : supp (𝔸 := ℕ) (Res.mk (∅ : Finset ℕ) (a, w)) ⊆ supp w := by
  simp [Res.supp_mk, supp_prod, h]

theorem noInvent : machine.NoInvent := by
  rintro ⟨f, u⟩ w O he o ho
  cases f with
  | tick =>
    obtain rfl := Option.some.inj he
    obtain rfl := ho
    exact (supp_state _ (Std.supp_punit _) w).trans Finset.subset_union_right
  | choose =>
    obtain rfl := Option.some.inj he
    rcases ho with rfl | rfl <;>
      exact (supp_state _ (Std.supp_choice _) w).trans Finset.subset_union_right

theorem valid : ∀ f, ((specs heapModel).sp f).Valid False := by
  intro f
  cases f with
  | tick =>
    intro a b h hh g w hj
    refine ⟨_, rfl, Set.singleton_ne_empty _, ?_⟩
    rintro o rfl
    exact ⟨∅, .unit, h, w, rfl, by simp, hj, hh,
      by simp [supp_prod, Std.supp_punit], False.elim⟩
  | choose => exact Std.chSpec_valid

end Silmaril.SSA.AssertionFlowcharts.UnitAction.Proofs
