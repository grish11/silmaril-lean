module

public import Silmaril.SSA.LocalDivergence.Orbits.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolLaw.Thms
import Silmaril.Proofs.SSA.LocalDivergence.Tables

/-! Determinacy of the structural turns of Neel Krishnaswami’s pools. -/

public section
namespace SSA.LocalDivergence.Proofs
universe u
open Nom Pool SepAlg
open scoped ProdAlg
variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [Nominal A X]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D B N : Finset A} {σ σ' : Cfg A S W F X} {g g' : Part A W F} {t : A}

variable {B' N' : Finset A} {σ'' : Cfg A S W F X}

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
private theorem nonbase_fresh
    (hn : ∀ k v κ p, σ.pool.val t ≠ some (Tree.node ⟨.inl k, v⟩ κ, p))
    (h : Step M sem σ g t B N σ') : B = ∅ ∨ ∃ x, B = {x} := by
  cases h with
  | base ht _ _ _ _ => exact (hn _ _ _ _ ht).elim
  | fork _ _ _ _ _ _ _ _ _ | newlock _ _ => exact .inr ⟨_, rfl⟩
  | _ => exact .inl rfl

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
theorem structural_unique (hg : σ.toTbl.Good sem)
    (hn : ∀ k v κ p, σ.pool.val t ≠ some (Tree.node ⟨.inl k, v⟩ κ, p))
    (h : Step M sem σ g t B N σ') (k : Step M sem σ g t B' N' σ'')
    (he : ∀ a ∈ B, ∀ b ∈ B', a = b) : B = B' ∧ N = N' ∧ σ' = σ'' := by
  cases h with
  | base ht _ _ _ _ => exact (hn _ _ _ _ ht).elim
  | ret ht =>
    obtain ⟨rfl, rfl, rfl⟩ := k.ret_inv ht
    exact ⟨rfl, rfl, rfl⟩
  | fork ht hp hx hj _ _ ha _ _ =>
    obtain ⟨_, _, _, _, _, _, rfl, rfl, _, hy, kj, _, _, ka, _, _, rfl⟩ := k.fork_inv ht
    obtain rfl := he _ (Finset.mem_singleton_self _) _ (Finset.mem_singleton_self _)
    obtain rfl := hp _ _ _ hx hy (Sub.of_join_left hj) (Sub.of_join_left kj)
    obtain rfl := join_cancel (join_comm hj) (join_comm kj)
    obtain ⟨_, hf, rfl⟩ := ha.fork_inv
    obtain ⟨_, kf, rfl⟩ := ka.fork_inv
    obtain rfl := join_func hf kf
    exact ⟨rfl, rfl, rfl⟩
  | newlock ht ha =>
    obtain ⟨_, _, _, _, rfl, rfl, ka, rfl⟩ := k.newlock_inv ht
    obtain rfl := he _ (Finset.mem_singleton_self _) _ (Finset.mem_singleton_self _)
    obtain ⟨rfl, rfl, rfl⟩ := create_unique ha ka
    exact ⟨rfl, rfl, rfl⟩
  | acquire ht ha =>
    obtain ⟨_, _, _, rfl, rfl, ka, rfl⟩ := k.acquire_inv ht
    obtain ⟨rfl, rfl, rfl⟩ := acquire_unique ha ka
    exact ⟨rfl, rfl, rfl⟩
  | release ht ha =>
    obtain ⟨_, _, _, rfl, rfl, ka, rfl⟩ := k.release_inv ht
    obtain ⟨rfl, rfl, rfl⟩ := release_unique hg ha ka
    exact ⟨rfl, rfl, rfl⟩
  | destroy ht ha =>
    obtain ⟨_, _, _, rfl, rfl, ka, rfl⟩ := k.destroy_inv ht
    obtain ⟨rfl, rfl, rfl⟩ := destroy_unique ha ka
    exact ⟨rfl, rfl, rfl⟩
  | join ht ha | detach ht ha | stop ht _ ha _ | stopRest ht _ _ ha hrest =>
    cases k with
    | ret kt => exact (Tree.ret_ne_node _ _ _ (Prod.mk.inj (Option.some.inj (kt.symm.trans ht))).1).elim
    | base kt _ _ _ _ | fork kt _ _ _ _ _ _ _ _ | newlock kt _ | acquire kt _
    | release kt _ | destroy kt _ =>
      cases Tree.node_act_inj (Prod.mk.inj (Option.some.inj (ht.symm.trans kt))).1
    | join kt ka | detach kt ka | stop kt _ ka _ | stopRest kt _ _ ka krest =>
      obtain ⟨eq, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans kt))
      first
      | solve | cases Tree.node_act_inj eq
      | solve | cases ha.symm.trans ka
      | cases Tree.node_act_inj eq
        obtain rfl := Tree.node_inj eq
        first
        | obtain ⟨rfl, rfl, rfl⟩ := join_unique ha ka
        | obtain ⟨rfl, rfl⟩ := detach_unique ha ka
        | obtain rfl := join_func hrest krest
        | cases ha.symm.trans ka
        exact ⟨rfl, rfl, rfl⟩

omit [Infinite A] in
private theorem align (h : B = ∅ ∨ ∃ x, B = {x}) (k : B' = ∅ ∨ ∃ x, B' = {x})
    (hd : Disjoint B D) (kd : Disjoint B' D) :
    ∃ π : FinPerm A, (∀ x ∈ D, π x = x) ∧ ∀ a ∈ B.map π.toEmbedding, ∀ b ∈ B', a = b := by
  rcases h with rfl | ⟨x, rfl⟩
  · exact ⟨1, fun _ _ => rfl, by simp⟩
  rcases k with rfl | ⟨y, rfl⟩
  · exact ⟨1, fun _ _ => rfl, by simp⟩
  refine ⟨FinPerm.swap x y, fun z hz => FinPerm.swap_apply_of_ne_of_ne
    (fun e => Finset.disjoint_singleton_left.mp hd (e ▸ hz))
    (fun e => Finset.disjoint_singleton_left.mp kd (e ▸ hz)), ?_⟩
  simp

theorem structural_orbit (hm : M.Equivariant)
    (hs : ∀ (π : FinPerm A) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (hg : σ.toTbl.Good sem) (hk : Supports (↑D : Set A) σ) (hf : supp g ⊆ D) (ht : t ∈ D)
    (hn : ∀ k v κ p, σ.pool.val t ≠ some (Tree.node ⟨.inl k, v⟩ κ, p))
    (h : Step M sem σ g t B N σ') (k : Step M sem σ g t B' N' σ'')
    (hd : Disjoint B D) (kd : Disjoint B' D) :
    ∃ π : FinPerm A, (∀ x ∈ D, π x = x) ∧ B.map π.toEmbedding = B' ∧
      N.map π.toEmbedding = N' ∧ π • σ' = σ'' := by
  obtain ⟨π, hp, he⟩ := align (nonbase_fresh hn h) (nonbase_fresh hn k) hd kd
  have ht' := h.smul hm hs π
  rw [hk π hp, (supports_iff_supp.mpr hf) π hp, hp _ ht] at ht'
  exact ⟨π, hp, structural_unique hg hn ht' k he⟩

end SSA.LocalDivergence.Proofs
