module

public import Silmaril.Proofs.SSA.ContextsComparison.Path

/-!
# Locality of calls in Neel Krishnaswami's `Pool.Holed`

Along a returning probe, only hole arguments admitted by a subpart of
one of the two states can affect the observation. This is stronger
than testing one fixed call and applies even inside loops.
-/

public section

namespace SSA.ContextsComparison.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W F : Type}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 F] {sem : F → Set (Part 𝔸 W F)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
  {H : ActSig} [∀ k, Nominal 𝔸 (H.Arg k)] [∀ k, Nominal 𝔸 (H.Ret k)]
  {s t : Part 𝔸 W F} {k : S.Kind} {v : S.Arg k} {b : S.Ret k}
  {ty : Pool.HoleTy 𝔸 W F H} {f g : Pool.Fill 𝔸 S F H}
  {X : Type} [Nominal 𝔸 X]
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W F)} {Sp : Finset 𝔸 → Set (Part 𝔸 W F)}
  {D : Finset 𝔸} {p q : Part 𝔸 W F}


variable (step : M.ActStep ⟨k, v⟩ s.1 ∅ b t.1) (tokens : s.2 = t.2)
include step tokens

theorem post {n : ℕ} {x : X} {c : Tree (thrSigF 𝔸 F S).R X}
    (h : Path (R := (thrSigF 𝔸 F S).R) ⟨.inl k, v⟩ b s t n p c q x)
    (hc : M.SafeD sem Q Sp D c p) :
    ∃ E, D ⊆ E ∧ Supports (↑E : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 F S).R X) ∧
      (x, q) ∈ Q E := by
  induction h generalizing D with
  | ret => exact ⟨D, Finset.Subset.refl _, hc.supports, hc.unfold.ret _ rfl⟩
  | node _ ih =>
    obtain ⟨w, hj, hs⟩ := (hc.unfold.base _ _ _ rfl _ _ (join_emp _)).2
      _ _ _ step (Finset.disjoint_empty_left _)
    rw [join_func (join_emp w) hj, tokens] at hs
    obtain ⟨E, hE, hx, hm⟩ := ih hs
    exact ⟨E, Finset.subset_union_left.trans (Finset.subset_union_left.trans hE), hx, hm⟩

theorem replay (hf : Pool.Fill.Has M sem ty ∅ f)
    (agree : ∀ u, u = s ∨ u = t → ∀ i z u₀ r, Join u₀ r u → u₀ ∈ ty.pre i z → f i z = g i z)
    {Φ : Pool.Fill 𝔸 S F H → Tree (thrSigF 𝔸 F S).R X} (hc : Pool.Holed M sem ty Φ Q Sp D p) :
    ∀ {n q x}, p = s ∨ p = t →
      Path (R := (thrSigF 𝔸 F S).R) ⟨.inl k, v⟩ b s t n p (Φ f) q x →
      Path (R := (thrSigF 𝔸 F S).R) ⟨.inl k, v⟩ b s t n p (Φ g) q x := by
  induction hc with
  | tree => exact fun _ h => h
  | hole hj hm _ _ _ =>
    intro n q x hp h
    dsimp only
    rwa [← agree _ hp _ _ _ _ hj hm]
  | conseq _ _ _ ih => exact ih
  | fork =>
    intro n q x hp h
    dsimp only at h
    generalize he : Tree.node _ _ = c at h
    cases h with
    | ret => exact (Tree.ret_ne_node _ _ _ he.symm).elim
    | node => cases congrArg ActSig.Act.kind (Tree.node_act_inj he)
  | bind _ _ _ _ hc _ ih ih' =>
    intro n q x hp h
    obtain ⟨i, j, u, z, rfl, h₁, h₂⟩ := h.split rfl
    obtain ⟨E, hE, hz, hm⟩ := post step tokens h₁ (hc.safe hf (Finset.empty_subset _))
    exact (ih hp h₁).bind (ih' E z u hE hz hm (h₁.stays hp) h₂)
  | @loop Y A _ _ Q D p C J sC a _ hD _ hc ha hm ih =>
    intro n q x hp h
    have hr := Rounds.of_path h
    clear h
    dsimp only
    induction hr generalizing D with
    | done h =>
      rw [Tree.dagger_fix]
      simpa only [Nat.zero_add] using (ih D _ _ hD ha hm hp h).bind
        (d := Sum.elim Tree.ret (Tree.dagger fun a => C a g)) (.ret _ _)
    | more h _ next =>
      obtain ⟨E, hE, hz, hj⟩ := post step tokens h ((hc D _ _ hD ha hm).safe hf (Finset.empty_subset _))
      rw [Tree.dagger_fix]
      exact (ih D _ _ hD ha hm hp h).bind
        (next (hD.trans hE) (Machine.supports_ret_inr.mp hz) hj (h.stays hp))

end SSA.ContextsComparison.Proofs
