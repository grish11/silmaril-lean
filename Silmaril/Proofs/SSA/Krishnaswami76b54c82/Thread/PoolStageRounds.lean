module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBack.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStageRounds
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.Tree

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.Tree
open _root_.SSA.Tree (bind bind_assoc bind_mono_right cases dagF dagger dagger_fix dagger_le
  dagger_rounds go ret ret_bind rounds)

section

variable {Act : Type u} {R : Act → Type u} {X Y : Type u}

theorem proof_dagF_rounds_succ (c : X → Tree R (Y ⊕ X)) (k : ℕ) (f : X → Tree R Y) :
    dagF (rounds c (k + 1)) f = dagF c (dagF (rounds c k) f) := by
  funext x
  show bind (bind (c x) _) _ = bind (c x) _
  rw [bind_assoc]
  congr 1
  funext z
  cases z with
  | inl y => exact ret_bind _ _
  | inr x' => rfl

theorem proof_dagF_rounds_zero (c : X → Tree R (Y ⊕ X)) (f : X → Tree R Y) :
    dagF (rounds c 0) f = f := by
  funext x
  show bind (ret (Sum.inr x)) _ = _
  rw [ret_bind]
  rfl

theorem proof_dagF_mono (c : X → Tree R (Y ⊕ X)) {f g : X → Tree R Y} (h : ∀ x, f x ≤ g x) (x : X) :
    dagF c f x ≤ dagF c g x := by
  refine bind_mono_right (c x) fun z => ?_
  cases z with
  | inl y => exact le_rfl
  | inr x' => exact h x'

theorem proof_dagF_rounds_comm (c : X → Tree R (Y ⊕ X)) (k : ℕ) (f : X → Tree R Y) :
    dagF (rounds c k) (dagF c f) = dagF c (dagF (rounds c k) f) := by
  induction k with
  | zero => rw [proof_dagF_rounds_zero, proof_dagF_rounds_zero]
  | succ k ih => rw [proof_dagF_rounds_succ, ih, proof_dagF_rounds_succ]

theorem proof_dagger_rounds_eq (c : X → Tree R (Y ⊕ X)) (n : ℕ) (x : X) :
    dagger (rounds c (n + 1)) x = dagger c x := by
  have hD : ∀ k, dagF (rounds c k) (dagger c) = dagger c := fun k =>
    funext fun x => (dagger_rounds c k x).symm
  have hDn : dagF (rounds c (n + 1)) (dagger (rounds c (n + 1))) = dagger (rounds c (n + 1)) :=
    funext fun x => (dagger_fix _ x).symm
  have h1 : ∀ x, dagger (rounds c (n + 1)) x ≤ dagger c x :=
    dagger_le _ fun x => by rw [hD]
  have h2 : ∀ x, dagger (rounds c (n + 1)) x ≤ dagF c (dagger (rounds c (n + 1))) x :=
    dagger_le _ fun x => by rw [proof_dagF_rounds_comm, hDn]
  have h3 : ∀ k x, dagF (rounds c k) (dagger (rounds c (n + 1))) x ≤
      dagF (rounds c (k + 1)) (dagger (rounds c (n + 1))) x := by
    intro k
    induction k with
    | zero => intro x; rw [proof_dagF_rounds_zero, proof_dagF_rounds_succ, proof_dagF_rounds_zero]; exact h2 x
    | succ k ih =>
      intro x
      rw [proof_dagF_rounds_succ, proof_dagF_rounds_succ c (k + 1)]
      exact proof_dagF_mono c ih x
  have h4 : ∀ k x, dagF (rounds c 1) (dagger (rounds c (n + 1))) x ≤
      dagF (rounds c (k + 1)) (dagger (rounds c (n + 1))) x := by
    intro k
    induction k with
    | zero => intro x; exact le_rfl
    | succ k ih => intro x; exact (ih x).trans (h3 (k + 1) x)
  have h5 : ∀ x, dagger c x ≤ dagger (rounds c (n + 1)) x := by
    refine dagger_le _ fun x => ?_
    have := h4 n x
    rw [hDn, proof_dagF_rounds_succ, proof_dagF_rounds_zero] at this
    exact this
  exact le_antisymm (h1 x) (h5 x)

theorem proof_go_rounds (c : X → Tree R (Y ⊕ X)) (n : ℕ) : go (rounds c (n + 1)) = go c := by
  unfold go
  rw [show dagger (rounds c (n + 1)) = dagger c from funext (proof_dagger_rounds_eq c n)]

end

end SSA.V76b54c82.Tree
