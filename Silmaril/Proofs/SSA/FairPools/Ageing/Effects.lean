module

public import Silmaril.SSA.FairPools.Ageing.Defs

/-!
# Changes to thread eligibility in a labelled source turn

The classification follows Neel Krishnaswami's `Machine.turn_cases`
and `Machine.turn_exits`, `lean/SSA/Thread/Pool.lean` in *ssa-v2*.
Here we retain the acting id. Only scheduler updates relevant to
eligibility are recorded.
-/

public section
universe u
namespace SSA.FairPools.Proofs
open Nom
variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W X : Type u}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W] [Nominal A X]
  {M : Machine A S W} {s t : St A S X} {w v : W} {i j : Thr A} {B : Finset A} {ℓ : A}
  {c d : St A S X × W} {p : ℕ → St A S X × W} {a : ℕ → Thr A}

inductive Edit (s : St A S X) (i : Thr A) : St A S X → Prop
  | base (u) : Edit s i (s.setTree i u)
  | fork (u a b) : a ∉ supp s → Edit s i ((s.setTree i u).addThr a b)
  | drop (u a) : s.JoinReady a → Edit s i ((s.setTree i u).dropThr a)
  | detach (u a) : Edit s i ((s.setTree i u).detach a)
  | free (u ℓ) : Edit s i ((s.setTree i u).setLock ℓ .free)
  | hold (u ℓ) : Requests s i ℓ → Edit s i ((s.setTree i u).setLock ℓ .held)
  | destroy (u ℓ) : Edit s i ((s.setTree i u).dropLock ℓ)

private theorem checked {r : St A S X} {P : Prop} {b : (thrSig A S).Act} {κ}
    (ht : s.tree i = some (Tree.node b κ)) (he : stepNode s i b κ = retIf P r)
    (hx : M.withSched.Exits (turn s i) w B (Sum.inr t) v) : P ∧ t = r := by
  by_cases hp : P
  · rw [turn_of_pos ht he hp] at hx
    obtain ⟨_,eq,_⟩ := M.withSched.exits_ret_iff.mp hx
    exact ⟨hp,Sum.inr.inj eq⟩
  obtain ⟨_,h⟩ := turn_of_neg ht he hp
  rw [h] at hx
  obtain ⟨_,_,_,_,⟨_,hO,_⟩,_⟩ := Machine.exits_node_iff.mp hx
  cases hO

theorem edit (h : Round M (s,w) i B (t,v)) : Edit s i t := by
  obtain ⟨hi,hB,hx⟩ := h
  dsimp only at hi hB hx
  obtain ⟨u,ht,he⟩ := St.mem_enabled.mp hi
  rcases thr_cases u with rfl | ⟨x,rfl⟩ | ⟨k,b,κ,rfl⟩ | ⟨κ,rfl⟩ | ⟨κ,rfl⟩ | ⟨a,κ,rfl⟩ |
    ⟨a,κ,rfl⟩ | ⟨κ,rfl⟩ | ⟨ℓ,κ,rfl⟩ | ⟨ℓ,κ,rfl⟩ | ⟨ℓ,κ,rfl⟩
  · rw [turn_bot ht] at hx
    exact (M.withSched.not_exits_bot hx).elim
  · exact (he.1 (ended_ret x)).elim
  · rw [turn_base ht] at hx
    obtain ⟨_,_,_,eq⟩ := Machine.exits_node_ret.mp hx
    rw [Sum.inr.inj eq]
    exact .base _
  · rw [turn_fork ht] at hx
    obtain ⟨_,ha,_,eq⟩ := Machine.exits_node_ret.mp hx
    obtain ⟨_,rfl,_⟩ := Machine.fresh_step ha
    rw [Sum.inr.inj eq]
    exact .fork _ _ _ (Finset.disjoint_singleton_left.mp hB)
  · exact (he.1 (ended_stop κ)).elim
  · obtain ⟨hr,rfl⟩ := checked ht (stepNode_join s i a κ) hx
    exact .drop _ _ hr
  · obtain ⟨_,rfl⟩ := checked ht (stepNode_detach s i a κ) hx
    exact .detach _ _
  · rw [turn_newlock ht] at hx
    obtain ⟨_,_,_,eq⟩ := Machine.exits_node_ret.mp hx
    rw [Sum.inr.inj eq]
    exact .free _ _
  · obtain ⟨_,rfl⟩ := checked ht (stepNode_acquire s i ℓ κ) hx
    exact .hold _ _ ⟨κ,ht⟩
  · obtain ⟨_,rfl⟩ := checked ht (stepNode_release s i ℓ κ) hx
    exact .free _ _
  · obtain ⟨_,rfl⟩ := checked ht (stepNode_destroy s i ℓ κ) hx
    exact .destroy _ _

end SSA.FairPools.Proofs
