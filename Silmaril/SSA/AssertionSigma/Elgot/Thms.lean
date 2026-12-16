module

public import Silmaril.SSA.AssertionSigma.PartialIteration.Thms
import Silmaril.Proofs.SSA.AssertionSigma.Elgot

/-!
# λ_lab over a presheaf dominance

Neel Krishnaswami, *SSA v2*, `notes/lab-sigma.md` §§4.4, 7.
The five iteration laws hold on the lifting monad itself.
-/

@[expose] public section

namespace Silmaril.SSA.AssertionSigma.Dominance

open CategoryTheory _root_.SSA

universe u

variable {C : Type u} [SmallCategory C] (D : Dominance C) [HasIteration D]

/-- The lifting monad with finite-run iteration. Only the empty sieve
and increasing countable joins are needed in addition to dominance. -/
@[implicit_reducible] def elgot : StrongElgotMonad (PSh C) where
  toStrongMonad := D.strong
  dagger := dagger
  fixpoint := by exact Proofs.dagger_fix D
  naturality := by exact Proofs.dagger_nat D
  codiagonal := by exact Proofs.dagger_codiag D
  uniformity := by exact Proofs.dagger_unif D
  strength U _ _ f := by exact Proofs.dagger_str D U f

theorem elgot_monad : D.elgot.toMonad = D.lifting := rfl

/-- Interpret the label calculus with presheaves for value types. -/
def indexed := D.elgot.toIndexedElgotFreyd

theorem sound_lab {S : Sig} (I : Interp S D.indexed)
    {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {a b : LTm S Γ L P}
    (h : LEqv a b) : I.interpL a = I.interpL b :=
  I.sound_lab h

open MonoidalCategory Opposite

/-- The indexed model keeps the parameter fixed through every back edge.
The right side is the original relational λ_lab semantics at one stage. -/
theorem indexed_run {U A B : PSh C} (f : U ⊗ A ⟶ D.lifting.obj (B ⊕ₒ A))
    (i : C) (u : U.obj (op i)) (x : A.obj (op i)) (y : B.obj (op i)) :
    y ∈ (D.graphEquiv (U ⊗ A) B (D.indexed.iter f)).val i (u, x) ↔
      TypeModel.Rel.Run ((D.graphEquiv _ _ f).val i) u x y :=
  Proofs.dagger_hat D f (D.elgot.hat f) (D.elgot.hat_eq f) i u x y

omit [HasIteration D] in
/-- A loop without any exit forces the empty domain to be open.
Even the type of an unrestricted dagger has this consequence. -/
theorem empty_of_dagger
    (d : ∀ X Y, (X ⟶ D.lifting.obj (Y ⊕ₒ X)) → (X ⟶ D.lifting.obj Y)) (i : C) :
    D.Open (⊥ : Sieve i) :=
  Proofs.empty_of_dagger D d i

/-- Truth alone cannot support unrestricted iteration over a nonempty base. -/
theorem total_no_dagger (i : C) :
    IsEmpty (∀ X Y, (X ⟶ (total C).lifting.obj (Y ⊕ₒ X)) → (X ⟶ (total C).lifting.obj Y)) :=
  ⟨fun d => bot_ne_top (show (⊥ : Sieve i) = ⊤ from (total C).empty_of_dagger d i)⟩

end Silmaril.SSA.AssertionSigma.Dominance
