module

public import Silmaril.SSA.Krishnaswami.Thread.PoolHoles.Thms

/-!
# Returning paths in Neel Krishnaswami's trees

New proof for P4. A probe follows one prescribed response, recording how
many times the action occurs. It can change the hidden state from `s` to
`t` on each occurrence. Silent rounds of a least fixed point require a
separate induction.
-/

public section

namespace SSA.ContextsComparison.Proofs

variable {Act : Type} {R : Act → Type} {W X Y : Type} {a : Act} {b : R a} {s t : W}

/-- A finite observation that only uses the indicated transition. -/
inductive Path (a : Act) (b : R a) (s t : W) : ℕ → W → Tree R X → W → X → Prop
  | ret (p : W) (x : X) : Path a b s t 0 p (Tree.ret x) p x
  | node {k : R a → Tree R X} {n q x} :
      Path a b s t n t (k b) q x → Path a b s t (n + 1) s (Tree.node a k) q x

namespace Path

variable {p q u : W} {n m : ℕ} {x : X} {y : Y} {c : Tree R X} {d : X → Tree R Y}

theorem ne_bot (h : Path a b s t n p c q x) : c ≠ ⊥ := by
  cases h with
  | ret => exact Ne.symm (Tree.bot_ne_ret _)
  | node => exact Ne.symm (Tree.bot_ne_node _ _)

theorem of_ret (h : Path a b s t n p c q x) {z : X} (e : c = Tree.ret z) :
    q = p ∧ x = z ∧ n = 0 := by
  cases h with
  | ret => exact ⟨rfl, Tree.ret_inj e, rfl⟩
  | node => exact (Tree.ret_ne_node _ _ _ e.symm).elim

theorem of_zero (h : Path a b s t 0 p c q x) : c = Tree.ret x := by
  cases h
  rfl

theorem stays (h : Path a b s t n p c q x) (hp : p = s ∨ p = t) : q = s ∨ q = t := by
  induction h with
  | ret => exact hp
  | node _ ih => exact ih (.inr rfl)

theorem bind (h : Path a b s t n p c q x) (hd : Path a b s t m q (d x) u y) :
    Path a b s t (m + n) p (Tree.bind c d) u y := by
  induction h with
  | ret => simpa only [Tree.ret_bind, Nat.add_zero] using hd
  | node _ ih => rw [Tree.bind_node]; exact .node (ih hd)

theorem split {e : Tree R Y} (h : Path a b s t n p e u y) (he : Tree.bind c d = e) :
    ∃ i j q x, j + i = n ∧ Path a b s t i p c q x ∧ Path a b s t j q (d x) u y := by
  induction h generalizing c with
  | ret =>
    rcases Tree.cases c with rfl | ⟨z, rfl⟩ | ⟨l, k, rfl⟩
    · rw [Tree.bot_bind] at he
      exact (Tree.bot_ne_ret _ he).elim
    · rw [Tree.ret_bind] at he
      exact ⟨0, 0, _, z, rfl, .ret _ _, he.symm ▸ .ret _ _⟩
    · rw [Tree.bind_node] at he
      exact (Tree.ret_ne_node _ _ _ he.symm).elim
  | node h ih =>
    rcases Tree.cases c with rfl | ⟨z, rfl⟩ | ⟨l, k, rfl⟩
    · rw [Tree.bot_bind] at he
      exact (Tree.bot_ne_node _ _ he).elim
    · rw [Tree.ret_bind] at he
      exact ⟨0, _, _, z, rfl, .ret _ _, he.symm ▸ .node h⟩
    · rw [Tree.bind_node] at he
      have ea := Tree.node_act_inj he
      subst l
      obtain ⟨i, j, q, z, eq, h₁, h₂⟩ := ih (congrFun (Tree.node_inj he) b)
      exact ⟨i + 1, j, q, z, congrArg Nat.succ eq, .node h₁, h₂⟩

end Path

/-- A finite number of rounds, including returns to the back edge with no action. -/
inductive Rounds (a : Act) (b : R a) (s t : W) (c : X → Tree R (Y ⊕ X)) :
    ℕ → W → X → W → Y → Prop
  | done {n p q x y} : Path a b s t n p (c x) q (.inl y) → Rounds a b s t c n p x q y
  | more {i j p q u x z y} : Path a b s t i p (c x) q (.inr z) →
      Rounds a b s t c j q z u y → Rounds a b s t c (j + i) p x u y

namespace Rounds

variable {p q : W} {n : ℕ} {x z : X} {y : Y} {c : X → Tree R (Y ⊕ X)}

theorem prepend (hs : Tree.Silent c x z) (h : Rounds a b s t c n p z q y) :
    Rounds a b s t c n p x q y := by
  induction hs with
  | refl => exact h
  | step e _ ih => exact more (i := 0) (e.symm ▸ Path.ret _ _) (ih h)

theorem of_path (h : Path a b s t n p (Tree.dagger c x) q y) : Rounds a b s t c n p x q y := by
  induction n using Nat.strongRecOn generalizing p x with
  | ind n ih =>
    obtain ⟨z, hs, hn, e⟩ := Tree.dagger_ne_bot h.ne_bot
    apply prepend hs
    rw [e, Tree.dagger_fix] at h
    obtain ⟨i, j, u, w, eq, h₁, h₂⟩ := h.split rfl
    cases w with
    | inl v =>
      obtain ⟨rfl, rfl, rfl⟩ := h₂.of_ret rfl
      rw [← eq, Nat.zero_add]
      exact done h₁
    | inr v =>
      have hi : i ≠ 0 := fun e => hn v (e ▸ h₁).of_zero
      exact eq ▸ more h₁ (ih j (by omega) h₂)

end Rounds

end SSA.ContextsComparison.Proofs
