module

public import Silmaril.SSA.RALockRegistry.Support.Defs

/-! Finite support of Neel Krishnaswami's view-lock families and the
discrete free-lock table in Parallel §§8 and 9.4(d).
See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockRegistry.Proofs

open Nom RA Machine SepAlg RALockTranslation
open scoped Pointwise

variable {A V Srt L X : Type} [DecidableEq A] [Infinite A] [Nominal A V]
  {El : Srt → Type} [∀ s, Nominal A (El s)] [DecidableEq L] [Nominal A X]
  {I : HInv A V} {l a : A} {s : Srt} {e : El s} {g : Registry A L El} {i : L}
  {F : Finset L} {B D : Finset A}

/-- An atom present throughout the orbit fixing D must belong to D. -/
private theorem forced {Y : Type} [Nominal A Y] {y : Y}
    (h : ∀ π : FinPerm A, (∀ b ∈ D, π b = b) → a ∈ supp (π • y)) : a ∈ D := by
  by_contra ha
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (D ∪ supp y)
  rw [Finset.mem_union, not_or] at hz
  let π := FinPerm.swap a z
  have hm := h π (fun b hb => FinPerm.swap_apply_of_ne_of_ne
    (fun eq => ha (eq ▸ hb)) (fun eq => hz.1 (eq ▸ hb)))
  rw [mem_supp_smul] at hm
  have eq : π⁻¹ a = z := by rw [← FinPerm.swap_apply_right a z, FinPerm.inv_apply_self]
  exact hz.2 (eq ▸ hm)

/-- Every realization contains the entire footprint. -/
theorem footprint_part {p : WStore A V} {b : El s} (hp : p ∈ (viewLock I l s e).sat b) :
    footprint I l ⊆ (↑(supp (𝔸 := A) p) : Set A) := by
  obtain ⟨-, σ, hi, U, hl, -, h⟩ := hp
  intro x hx
  rw [(wfInv A V).supp_val]
  by_cases eq : x = l
  · subst x
    exact Store.mem_supp_of_val hl
  obtain ⟨σ', hi', hn⟩ := hx.resolve_left eq
  rcases h x eq with ⟨he, -⟩ | ⟨v, H, T, -, hw, -⟩
  · exact (hn ((I.dom σ σ' hi hi' x).mp he)).elim
  · exact Store.mem_supp_of_val hw

/-- Empty families can erase their parameters. For a realizable family
even its least support includes the footprint. -/
theorem footprint_family (hp : ((viewLock I l s e).sat e).Nonempty) :
    footprint I l ⊆ (↑(supp (𝔸 := A) (viewLock I l s e)) : Set A) := by
  obtain ⟨p, hp⟩ := hp
  intro x hx
  refine forced (y := p) fun π hπ => ?_
  have hm := Fam.mem_smul_sat (π := π) |>.mpr hp
  rw [smul_eq_of_fixes_supp hπ] at hm
  exact footprint_part hm hx

/-- The common support premise of plan_parallel bounds every usable
key and every guarded address, even for an infinite index type. -/
theorem registration_bound (hD : ∀ j, supp (g.family j) ⊆ D) (hi : (g.locks.R i).Nonempty) :
    footprint (g.inv i) (g.key i) ⊆ (↑D : Set A) := by
  exact fun _ hx => hD i (footprint_family hi hx)

/-- A free entry requires the footprint in the shared store. -/
theorem free_part {w : WStore A (Val A)}
    (hw : (w, Free.some F) ∈ LockInv g.locks) (hi : i ∈ F) :
    footprint (g.inv i) (g.key i) ⊆ (↑(supp (𝔸 := A) w) : Set A) := by
  obtain ⟨G, ρ, γ, he, hb, hj⟩ := hw
  obtain rfl := Free.some.inj he
  obtain ⟨p, q, hp, -, hq⟩ := hb.erase hi
  intro x hx
  change x ∈ supp w
  rw [WStore.w1 _ _ _ hj, WStore.w1 _ _ _ hq]
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (footprint_part hp hx))

/-- Supporting the whole shared invariant already forces a common bound.
The free-index component is discrete even if the indices are names. -/
theorem invariant_bound (hD : Supports (↑D : Set A) (LockInv g.locks))
    (hi : (g.locks.R i).Nonempty) : footprint (g.inv i) (g.key i) ⊆ (↑D : Set A) := by
  obtain ⟨p, hp⟩ := hi
  have hm : (p, Free.some {i}) ∈ LockInv g.locks :=
    ⟨{i}, p, emp, rfl, .cons (Finset.notMem_empty _) hp .nil (join_emp p), join_emp p⟩
  intro x hx
  refine forced (y := p) fun π hπ => ?_
  have hh : (π • p, Free.some {i}) ∈ LockInv g.locks := hD.smul_mem hπ hm
  exact free_part hh (Finset.mem_singleton_self _) hx

end SSA.RALockRegistry.Proofs
