module

public import Silmaril.SSA.VectorTypicality.Defs
import Mathlib.GroupTheory.GroupAction.Defs

/- New proofs for Neel Krishnaswami’s ssa-v2, §§4.10 and 6.4 of lab-assertions.md.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.VectorTypicality

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty}

private theorem names_in_value (π ρ : FinPerm N) (A : sig.Ty) (a : (model N).ty A)
    (h : π • a = ρ • a) : ∀ i ∈ supp a, π i = ρ i := by
  induction A with
  | base b =>
    cases b with
    | loc | tid | lck =>
      change ∀ i ∈ supp (a : N), π i = ρ i
      rw [supp_name]
      exact fun i hi => Finset.mem_singleton.mp hi ▸ h
    | val =>
      cases a with
      | num v => rw [Val.supp_num]; simp
      | name l =>
        rw [Val.supp_name]
        exact fun i hi => Finset.mem_singleton.mp hi ▸ Val.name.inj h
  | unit => rw [supp_punit]; simp
  | zero => exact a.elim
  | prod A B ha hb =>
    obtain ⟨a, b⟩ := a
    rw [supp_prod]
    exact fun i hi => (Finset.mem_union.mp hi).elim (ha a (congrArg Prod.fst h) i)
      (hb b (congrArg Prod.snd h) i)
  | sum A B ha hb =>
    cases a with
    | inl a => rw [supp_inl]; exact ha a (Sum.inl.inj h)
    | inr b => rw [supp_inr]; exact hb b (Sum.inr.inj h)

/-- A standard environment has ordered data. Two permutations acting
alike on it agree pointwise on its support. -/
theorem Proofs.names_in_env (π ρ : FinPerm N) (γ : (model N).env Γ)
    (h : π • γ = ρ • γ) : ∀ i ∈ supp γ, π i = ρ i := by
  induction Γ with
  | nil => rw [supp_punit]; simp
  | cons A Γ ih =>
    obtain ⟨δ, a⟩ := γ
    rw [supp_cons]
    exact fun i hi => (Finset.mem_union.mp hi).elim (ih δ (congrArg Prod.fst h) i)
      (names_in_value π ρ A a (congrArg Prod.snd h) i)

/-- Choose one orbit of ordered presentations over each orbit of
environments. This preserves existence, without ordering the name type
or assuming that restriction is injective at a fixed vector. -/
theorem Proofs.select (R : Post N Γ A)
    (hs : ∀ γ ys a u, u ∈ R.sat γ ys a → supp (a, u) ⊆ supp γ ∪ ys.toFinset) :
    ∃ Q : Post N Γ A, Q.Functional ∧ (∀ γ ys a, Q.sat γ ys a ⊆ R.sat γ ys a) ∧
      ∀ γ, (∃ ys a u, u ∈ R.sat γ ys a) → ∃ zs b v, v ∈ Q.sat γ zs b := by
  classical
  let D := (model N).env Γ × List N × (model N).ty A × Heap N
  let choices (O : Set ((model N).env Γ)) : Set D :=
    {t | t.1 ∈ O ∧ t.2.2.2 ∈ R.sat t.1 t.2.1 t.2.2.1}
  let pick (O : Set ((model N).env Γ)) : Set D :=
    if h : (choices O).Nonempty then {h.choose} else ∅
  have sub O : pick O ⊆ choices O := by
    unfold pick
    split
    · rename_i h; exact Set.singleton_subset_iff.mpr h.choose_spec
    · exact Set.empty_subset _
  have uniq O : (pick O).Subsingleton := by
    unfold pick
    split <;> simp
  let Q : Post N Γ A := {
    sat γ ys a := {u | ∃ t ∈ pick (MulAction.orbit (FinPerm N) γ), ∃ π : FinPerm N,
      π • t.1 = γ ∧ t.2.1.map π = ys ∧ π • t.2.2 = (a, u)}
    perm ρ γ ys a u := by
      rintro ⟨t, ht, π, eg, ey, eu⟩
      rw [MulAction.orbit_smul]
      refine ⟨t, ht, ρ * π, by rw [mul_smul, eg], ?_, by rw [mul_smul, eu]; rfl⟩
      rw [← ey, List.map_map]
      rfl }
  refine ⟨Q, ?_, ?_, ?_⟩
  · rintro γ ys a b u v ⟨t, ht, π, eg, ey, eu⟩ ⟨t', ht', ρ, eg', ey', eu'⟩
    obtain rfl := uniq _ ht ht'
    rw [← eu, ← eu']
    apply smul_eq_of_eqOn_supp
    intro i hi
    rcases Finset.mem_union.mp (hs _ _ _ _ (sub _ ht).2 hi) with h | h
    · exact Proofs.names_in_env π ρ _ (eg.trans eg'.symm) i h
    · exact List.map_inj_left.mp (ey.trans ey'.symm) i (List.mem_toFinset.mp h)
  · rintro γ ys a u ⟨⟨δ, zs, b, v⟩, ht, π, rfl, rfl, eq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact R.perm π δ zs b v (sub _ ht).2
  · rintro γ ⟨ys, a, u, hu⟩
    let O := MulAction.orbit (FinPerm N) γ
    have h : (choices O).Nonempty := ⟨(γ, ys, a, u), ⟨1, one_smul _ _⟩, hu⟩
    have hp : (pick O).Nonempty := by simp [pick, h]
    obtain ⟨⟨δ, zs, b, v⟩, ht⟩ := hp
    obtain ⟨π, he⟩ := (sub _ ht).1
    have eg : π⁻¹ • δ = γ := by rw [← show π • γ = δ from he, inv_smul_smul]
    exact ⟨zs.map (π⁻¹ : FinPerm N), π⁻¹ • b, π⁻¹ • v, _, ht, π⁻¹, eg, rfl, rfl⟩

end SSA.VectorTypicality
