module

public import Silmaril.SSA.AssertionSigma.PartialIteration.Defs
import Silmaril.Proofs.SSA.AssertionSigma.PartialIteration

/-! # Iteration of open partial maps with stage-dependent exits -/

@[expose] public section

namespace Silmaril.SSA.AssertionSigma.Dominance

open CategoryTheory MonoidalCategory Opposite _root_.SSA

universe u

variable {C : Type u} [SmallCategory C] {D : Dominance C} {A B E U : PSh C}

theorem graph_desc (p : A ⟶ D.lifting.obj E) (q : B ⟶ D.lifting.obj E) :
    D.graphEquiv _ _ (Distributive.desc p q) =
      (D.graphEquiv _ _ p).copair (D.graphEquiv _ _ q) :=
  Proofs.graph_desc p q

variable [HasIteration D] (p : D.Map A (B ⊕ₒ A))

theorem approx_mono (i : C) : Monotone (fun n => (p.approx n).val i) :=
  Proofs.approx_mono p i

/-- Finite reachability defines another open partial map. -/
def Map.iterate : D.Map A B where
  val i := runs (p.val i)
  single h k := by exact Proofs.reach_single p h k
  restrict f _ _ h := by exact Proofs.reach_restrict p f h
  domain_open x := by exact Proofs.reach_open p _ (fun _ => rfl) x

theorem iterate_approx (i : C) (x : A.obj (op i)) (y : B.obj (op i)) :
    y ∈ p.iterate.val i x ↔ ∃ n, y ∈ (p.approx n).val i x :=
  Proofs.reach_approx p i x y

theorem iterate_fix : p.iterate = p.unroll p.iterate := by
  ext i x y
  exact TypeModel.reach_fix _ _ _

/-- The fixed point is least in the partial-map order, even if the
observable tests cannot separate all the points of B. -/
theorem iterate_le (q : D.Map A B) (i : C) (h : (p.unroll q).val i ≤ q.val i) :
    p.iterate.val i ≤ q.val i :=
  Proofs.reach_le p q i h

/-- The action on any continuation is the may interpretation of finite runs. -/
theorem sat_iterate (q : U ⟶ D.power B) {i : C} (u : U.obj (op i)) x :
    Sat (q ≫ p.iterate.preimage) u x ↔ ∃ y, TypeModel.Reach (p.val i) x y ∧ Sat q u y :=
  sat_preimage p.iterate q u x

/-- §7 induction in arbitrary context. Take U = Σ^B and q = id to
compare whole transformers. The candidate need not represent a partial map. -/
theorem iterate_induction (q : U ⟶ D.power B) (r : U ⟶ D.power A)
    (h : ∀ i (u : U.obj (op i)),
      may (p.val i) (exits {y | Sat q u y} {x | Sat r u x}) ⊆ {x | Sat r u x})
    {i : C} (u : U.obj (op i)) {x} (hx : Sat (q ≫ p.iterate.preimage) u x) : Sat r u x :=
  may_induct (h i u) ((sat_iterate p q u x).mp hx)

/-- Actual Kleisli dagger. Its classifier retains the stage of each partial exit. -/
def dagger (f : A ⟶ D.lifting.obj (B ⊕ₒ A)) : A ⟶ D.lifting.obj B :=
  (D.graphEquiv _ _).symm (D.graphEquiv _ _ f).iterate

@[simp] theorem graph_dagger (f : A ⟶ D.lifting.obj (B ⊕ₒ A)) :
    D.graphEquiv _ _ (dagger f) = (D.graphEquiv _ _ f).iterate :=
  Equiv.apply_symm_apply _ _

end Silmaril.SSA.AssertionSigma.Dominance
