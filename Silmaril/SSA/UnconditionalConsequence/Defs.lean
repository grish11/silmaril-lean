module

public import Silmaril.SSA.Krishnaswami.Model.Rel.Thms

/-!
# Uniform cost comparison of relational computations

New Silmaril extension of Neel Krishnaswami's `ssa-v2` relational model.
See `NOTICES/KrishnaswamiSSA` and `lean/SSA/Model/Rel.lean`.
-/

@[expose] public section

namespace Silmaril.SSA.UnconditionalConsequence

universe u
variable {D E A B C : Type u}

/-- A return with a natural number cost. -/
abbrev Cost (D A : Type u) := D → A → ℕ → Prop

namespace Cost

/-- Every return of f has a matching return of g with bounded overhead.
One multiplier works for all inputs, outputs and costs. -/
def Covers (f g : Cost D A) : Prop :=
  ∃ k : ℕ, ∀ d a n, f d a n → ∃ m, g d a m ∧ m + 1 ≤ k * (n + 1)

theorem Covers.refl (f : Cost D A) : Covers f f :=
  ⟨1, fun _ _ n p => ⟨n, p, by simp⟩⟩

def reidx (v : E → D) (f : Cost D A) : Cost E A := fun e => f (v e)

def pure (v : D → A) : Cost D A := fun d a n => a = v d ∧ n = 0

def bind (f : Cost D A) (g : Cost (D × A) B) : Cost D B :=
  fun d b n => ∃ a i j, f d a i ∧ g (d, a) b j ∧ n = i + j

def case (f : Cost (D × A) C) (g : Cost (D × B) C) : Cost (D × (A ⊕ B)) C :=
  fun p => p.2.elim (fun a => f (p.1, a)) (fun b => g (p.1, b))

/-- Charge one unit per back edge, in addition to all body costs. -/
inductive Run (f : Cost (D × A) (B ⊕ A)) (d : D) : A → B → ℕ → Prop
  | done {a b n} : f (d, a) (.inl b) n → Run f d a b n
  | step {a a' b i j} : f (d, a) (.inr a') i → Run f d a' b j → Run f d a b (i + 1 + j)

def iter (f : Cost (D × A) (B ⊕ A)) : Cost (D × A) B := fun p => Run f p.1 p.2

end Cost
end Silmaril.SSA.UnconditionalConsequence
