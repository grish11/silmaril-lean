module

public import Silmaril.SSA.AssertionFlowcharts.Defs

/-! A return from a least fixed point has a finite witness. -/

public section

namespace Silmaril.SSA.AssertionFlowcharts.Proofs

open _root_.SSA

variable {Act : Type} {R : Act → Type} {X Y Z : Type}

theorem bind_returns (t : Tree R X) (f : X → Tree R Y) (y : Y) :
    t.bind f = Tree.ret y ↔ ∃ x, t = Tree.ret x ∧ f x = Tree.ret y := by
  constructor
  · intro h
    rcases t.cases with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [Tree.bot_bind] at h
      exact (Tree.bot_ne_ret y h).elim
    · exact ⟨x, rfl, (Tree.ret_bind ..).symm.trans h⟩
    · rw [Tree.bind_node] at h
      exact (Tree.ret_ne_node _ _ _ h.symm).elim
  · rintro ⟨x, rfl, h⟩
    rw [Tree.ret_bind, h]

theorem same_bind {t u : Tree R X} {f g : X → Tree R Y} (eq : SameReturn t u)
    (next : ∀ x, t = Tree.ret x → SameReturn (f x) (g x)) :
    SameReturn (t.bind f) (u.bind g) := by
  intro y
  rw [bind_returns, bind_returns]
  constructor
  · rintro ⟨x, hx, hy⟩
    exact ⟨x, (eq x).mp hx, (next x hx y).mp hy⟩
  · rintro ⟨x, hx, hy⟩
    have ht := (eq x).mpr hx
    exact ⟨x, ht, (next x ht y).mpr hy⟩

private inductive Path (c : X → Tree R (Y ⊕ X)) (y : Y) : X → Prop
  | exit {x} : c x = Tree.ret (.inl y) → Path c y x
  | step {x x'} : c x = Tree.ret (.inr x') → Path c y x' → Path c y x

private theorem returns {c : X → Tree R (Y ⊕ X)} {x : X} {y : Y} :
    Tree.dagger c x = Tree.ret y ↔ Path c y x := by
  constructor
  · intro h
    obtain ⟨z, chain, last, he⟩ := Tree.dagger_ne_bot (fun hb => Tree.bot_ne_ret _ (hb.symm.trans h))
    have hz := he.symm.trans h
    rw [Tree.dagger_fix, bind_returns] at hz
    obtain ⟨a | b, ha, hv⟩ := hz
    · have : a = y := Tree.ret_inj hv
      subst a
      suffices ∀ {x z}, Tree.Silent c x z → Path c y z → Path c y x from this chain (.exit ha)
      intro _ _ p
      induction p with
      | refl => exact id
      | step h _ ih => exact fun tail => .step h (ih tail)
    · exact (last _ ha).elim
  · intro h
    induction h with
    | exit h => rw [Tree.dagger_fix, h, Tree.ret_bind]; rfl
    | step h _ ih => exact (Tree.dagger_of_silent_step h).trans ih

variable {c d : X → Tree R (Y ⊕ X)} {P : X → Prop}

theorem loop_congr (inv : ∀ x x', P x → c x = Tree.ret (.inr x') → P x')
    (eq : ∀ x, P x → SameReturn (c x) (d x)) {x : X} (hx : P x) :
    SameReturn (Tree.dagger c x) (Tree.dagger d x) := by
  intro y
  rw [returns, returns]
  constructor
  · intro h
    induction h with
    | exit h => exact .exit ((eq _ hx _).mp h)
    | step h _ ih => exact .step ((eq _ hx _).mp h) (ih (inv _ _ hx h))
  · intro h
    induction h with
    | exit h => exact .exit ((eq _ hx _).mpr h)
    | step h _ ih =>
      have hc := (eq _ hx _).mpr h
      exact .step hc (ih (inv _ _ hx hc))

theorem loop_post {Q : Y → Prop} (inv : ∀ x x', P x → c x = Tree.ret (.inr x') → P x')
    (out : ∀ x y, P x → c x = Tree.ret (.inl y) → Q y)
    {x : X} (hx : P x) {y : Y} (hy : Tree.dagger c x = Tree.ret y) : Q y := by
  rw [returns] at hy
  induction hy with
  | exit h => exact out _ _ hx h
  | step h _ ih => exact ih (inv _ _ hx h)

variable {d' : Z → Tree R (Y ⊕ Z)} {m : X → Tree R Z}

/-- Simulation of partial return graphs. The mediator may itself take
actions, in which case there is no silent output at that input. -/
theorem loop_sim (inv : ∀ x x', P x → c x = Tree.ret (.inr x') → P x')
    (hex : ∀ x y, P x → (c x = Tree.ret (.inl y) ↔
      ∃ z, m x = Tree.ret z ∧ d' z = Tree.ret (.inl y)))
    (hst : ∀ x z', P x → ((∃ x', c x = Tree.ret (.inr x') ∧ m x' = Tree.ret z') ↔
      ∃ z, m x = Tree.ret z ∧ d' z = Tree.ret (.inr z')))
    {x : X} (hx : P x) :
    SameReturn (Tree.dagger c x) ((m x).bind (Tree.dagger d')) := by
  intro y
  simp only [bind_returns, returns]
  constructor
  · intro h
    induction h with
    | exit h =>
      obtain ⟨z, hm, hd⟩ := (hex _ _ hx).mp h
      exact ⟨z, hm, .exit hd⟩
    | step h _ ih =>
      obtain ⟨z', hm, hd⟩ := ih (inv _ _ hx h)
      obtain ⟨z, hm', step⟩ := (hst _ _ hx).mp ⟨_, h, hm⟩
      exact ⟨z, hm', .step step hd⟩
  · rintro ⟨z, hm, h⟩
    induction h generalizing x with
    | exit h => exact .exit ((hex _ _ hx).mpr ⟨_, hm, h⟩)
    | step h _ ih =>
      obtain ⟨x', step, hm'⟩ := (hst _ _ hx).mpr ⟨_, hm, h⟩
      exact .step step (ih (inv _ _ hx step) hm')

end Silmaril.SSA.AssertionFlowcharts.Proofs
