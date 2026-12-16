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

end Silmaril.SSA.AssertionSigma.Dominance
