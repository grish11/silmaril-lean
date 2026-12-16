module

public import Silmaril.SSA.ExecGhost.Trees.Thms

/-!
# Structural erasure with unguarded recursion

New Silmaril definitions for Neel Krishnaswami's S12. Infinite
observation prefixes can only be projected to divergence.
-/

@[expose] public section

namespace SSA.ExecGhost

variable {𝔸 X : Type} {S : ActSig.{0}}

/-- One layer of an erasure allowing divergence. A productive head
still has a finite observation prefix. If the target is bottom, an
observation can continue without consuming the bound. -/
inductive Stage (p : S.Kind → Kind) (R : Thread 𝔸 S X → Thread 𝔸 S X → Prop) :
    ℕ → Thread 𝔸 S X → Thread 𝔸 S X → Prop
  | ready {n t u} : Head p R t u → Stage p R n t u
  | observe {n u} (k : S.Kind) (v : S.Arg k) (f : (thrSig 𝔸 S).R ⟨.inl k, v⟩ → Thread 𝔸 S X) :
      p k = .observe → (∀ b, Stage p R n (f b) u) →
      Stage p R (n + 1) (Tree.node ⟨.inl k, v⟩ f) u
  | spin {n} (k : S.Kind) (v : S.Arg k) (f : (thrSig 𝔸 S).R ⟨.inl k, v⟩ → Thread 𝔸 S X) :
      p k = .observe → (∀ b, R (f b) ⊥) → Stage p R n (Tree.node ⟨.inl k, v⟩ f) ⊥

/-- Greatest fixed point across visible heads or prefixes leading to bottom. -/
def Projects (p : S.Kind → Kind) (t u : Thread 𝔸 S X) : Prop :=
  ∃ R, R t u ∧ ∀ c d, R c d → ∃ n, Stage p R n c d

noncomputable def delay (p : S.Kind → Kind) (t u : Thread 𝔸 S X) : ℕ :=
  sInf {n | Stage p (Projects p) n t u}

end SSA.ExecGhost
