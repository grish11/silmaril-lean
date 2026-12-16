module

public import Silmaril.SSA.ExecGhost.Support.Defs

/-! # Name permutations and uniqueness for decision 45 erasure -/

public section

namespace SSA.ExecGhost.Proofs

open Nom

variable {𝔸 X : Type} {S : ActSig.{0}} {p : S.Kind → Kind} {t u v : Thread 𝔸 S X}

/-- With inhabited observation sorts there is at most one projection. -/
theorem projects_unique (inhabited : InhabitedObs p) (h : Projects p t u) (k : Projects p t v) :
    u = v := by
  let R (c d : Thread 𝔸 S X) := ∃ s, Projects p s c ∧ Projects p s d
  refine Tree.eq_of_bisim R ?_ ⟨t, h, k⟩
  rintro c d ⟨s, hc, hd⟩
  generalize he : delay p s c + delay p s d = n
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    rcases projects_cases hc with a | ⟨j, w, f, rfl, hp, hf⟩
    · rcases projects_cases hd with b | ⟨j, w, f, rfl, hp, _⟩
      · cases a with
        | bot => exact .inl (head_bot b).symm
        | ret _ => exact .inl (head_ret b).symm
        | node op f g _ hfg =>
          obtain ⟨_, l, rfl, hfl⟩ := head_node b
          exact .inr (.inr (.inr ⟨op, g, l, rfl, rfl, fun x => ⟨f x, hfg x, hfl x⟩⟩))
      · exact Kind.noConfusion ((head_node a).1.symm.trans hp)
    · rcases projects_cases hd with b | ⟨j', w', g, e, _, hg⟩
      · exact Kind.noConfusion ((head_node b).1.symm.trans hp)
      · cases Tree.node_act_inj e
        cases Tree.node_inj e
        obtain ⟨x⟩ := inhabited j hp
        rcases (hf x).2 with h₁ | rfl <;> rcases (hg x).2 with h₂ | rfl
        · exact ih _ (he ▸ Nat.add_lt_add h₁ h₂) _ (hf x).1 (hg x).1 rfl
        · have le : delay p (f x) ⊥ ≤ delay p (Tree.node ⟨.inl j, w⟩ f) ⊥ :=
            by rw [delay_bot (hg x).1, delay_bot hd]
          exact ih _ (he ▸ Nat.add_lt_add_of_lt_of_le h₁ le) _ (hf x).1 (hg x).1 rfl
        · have le : delay p (f x) ⊥ ≤ delay p (Tree.node ⟨.inl j, w⟩ f) ⊥ :=
            by rw [delay_bot (hf x).1, delay_bot hc]
          exact ih _ (he ▸ Nat.add_lt_add_of_le_of_lt le h₂) _ (hf x).1 (hg x).1 rfl
        · exact .inl rfl

/-- With inhabited observation sorts there is at most one erased tree. -/
theorem erases_unique (inhabited : InhabitedObs p) (h : Erases p t u) (k : Erases p t v) :
    u = v := by
  exact projects_unique inhabited (projects_of_erases h) (projects_of_erases k)

variable [DecidableEq 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

theorem erases_smul (π : FinPerm 𝔸) (h : Erases p t u) : Erases p (π • t) (π • u) := by
  let R (a b : Thread 𝔸 S X) := ∃ c d, Erases p c d ∧ a = π • c ∧ b = π • d
  refine ⟨R, ⟨t, u, h, rfl, rfl⟩, ?_⟩
  rintro _ _ ⟨c, d, h, rfl, rfl⟩
  have go : ∀ n c d, Layer p (Erases p) n c d → Layer p R n (π • c) (π • d) := by
    intro n c d hl
    induction hl with
    | ready h =>
      cases h with
      | ret x => rw [Tree.smul_ret]; exact .ready (.ret _)
      | bot => rw [Tree.smul_bot]; exact .ready .bot
      | node a f g hp hf =>
        rw [Tree.smul_node, Tree.smul_node]
        exact .ready (.node _ _ _ hp fun b => ⟨_, _, hf _, rfl, rfl⟩)
    | observe k v f hp _ ih =>
      rw [Tree.smul_node]
      exact .observe k (π • v) _ hp fun b => ih _
  exact ⟨_, go _ _ _ (erases_layer h)⟩

theorem erases_supports (inhabited : InhabitedObs p) (h : Erases p t u)
    {D : Set 𝔸} (ht : Supports D t) : Supports D u := by
  intro π hπ
  have hh := erases_smul π h
  rw [ht π hπ] at hh
  exact erases_unique inhabited hh h

theorem projects_smul (π : FinPerm 𝔸) (h : Projects p t u) : Projects p (π • t) (π • u) := by
  let R (a b : Thread 𝔸 S X) := ∃ c d, Projects p c d ∧ a = π • c ∧ b = π • d
  refine ⟨R, ⟨t, u, h, rfl, rfl⟩, ?_⟩
  rintro _ _ ⟨c, d, h, rfl, rfl⟩
  have go : ∀ n c d, Stage p (Projects p) n c d → Stage p R n (π • c) (π • d) := by
    intro n c d hl
    induction hl with
    | ready h =>
      cases h with
      | ret x => rw [Tree.smul_ret]; exact .ready (.ret _)
      | bot => rw [Tree.smul_bot]; exact .ready .bot
      | node a f g hp hf =>
        rw [Tree.smul_node, Tree.smul_node]
        exact .ready (.node _ _ _ hp fun b => ⟨_, _, hf _, rfl, rfl⟩)
    | observe k v f hp _ ih =>
      rw [Tree.smul_node]
      exact .observe k (π • v) _ hp fun b => ih _
    | spin k v f hp hf =>
      rw [Tree.smul_node, Tree.smul_bot]
      exact .spin k (π • v) _ hp fun b => ⟨_, _, hf _, rfl, (Tree.smul_bot π).symm⟩
  exact ⟨_, go _ _ _ (projects_stage h)⟩

theorem projects_supports (inhabited : InhabitedObs p) (h : Projects p t u)
    {D : Set 𝔸} (ht : Supports D t) : Supports D u := by
  intro π hπ
  have hh := projects_smul π h
  rw [ht π hπ] at hh
  exact projects_unique inhabited hh h

private theorem mapLink {R : Thread 𝔸 S X → Thread 𝔸 S X → Prop}
    (hr : ∀ (π : FinPerm 𝔸) {t u}, R t u → R (π • t) (π • u))
    (π : FinPerm 𝔸) {σ τ : St 𝔸 S X} (h : Link R σ τ) :
    Link R (π • σ) (π • τ) := by
  refine ⟨by rw [St.smul_lk, St.smul_lk, h.locks], ?_,
    by rw [St.smul_threads, St.smul_threads, h.ids], ?_⟩
  · intro a
    obtain ⟨b, rfl⟩ := π.val.surjective a
    exact (St.smul_mode π σ b).trans ((h.modes b).trans (St.smul_mode π τ b).symm)
  · intro i t u ht hu
    have a := St.smul_tree π⁻¹ (π • σ) i
    have b := St.smul_tree π⁻¹ (π • τ) i
    rw [inv_smul_smul, ht, Option.map_some] at a
    rw [inv_smul_smul, hu, Option.map_some] at b
    simpa using hr π (h.atId a b)

theorem link_smul (π : FinPerm 𝔸) {σ τ : St 𝔸 S X} (h : Link (Erases p) σ τ) :
    Link (Erases p) (π • σ) (π • τ) := by
  exact mapLink (fun π _ _ h => erases_smul π h) π h

theorem projected_link_smul (π : FinPerm 𝔸) {σ τ : St 𝔸 S X} (h : Link (Projects p) σ τ) :
    Link (Projects p) (π • σ) (π • τ) := by
  exact mapLink (fun π _ _ h => projects_smul π h) π h

end SSA.ExecGhost.Proofs
