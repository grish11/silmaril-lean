module

public import Silmaril.SSA.UnconditionalConsequence.Freyd
import Silmaril.Proofs.SSA.UnconditionalConsequence.Fixpoint
import Silmaril.Proofs.SSA.UnconditionalConsequence.Naturality
import Silmaril.Proofs.SSA.UnconditionalConsequence.Codiagonal
import Silmaril.Proofs.SSA.UnconditionalConsequence.Uniformity

/-! # An indexed Elgot Freyd category sensitive to asymptotic iteration cost -/

@[expose] public section

namespace Silmaril.SSA.UnconditionalConsequence

universe u

/-- This background uses exactly Set's usual types and functions.
Reindexing, including pure simulation, has no computability or cost restriction. -/
def model : _root_.SSA.IndexedElgotFreyd.{u} (Type u) where
  toIndexedFreyd := freyd
  iter := Hom.iter
  reidx_iter u f := by
    exact Quotient.inductionOn f fun f =>
      congrArg Hom.mk (Silmaril.Proofs.SSA.UnconditionalConsequence.reidx_iter f u)
  iter_fix f := by
    exact Quotient.inductionOn f fun f => Silmaril.Proofs.SSA.UnconditionalConsequence.iter_fix f
  iter_bind g h := by
    exact Quotient.inductionOn₂ g h fun g h =>
      congrArg Hom.mk (Silmaril.Proofs.SSA.UnconditionalConsequence.iter_bind g h)
  iter_codiag g := by
    exact Quotient.inductionOn g fun g =>
      congrArg Hom.mk (Silmaril.Proofs.SSA.UnconditionalConsequence.iter_codiag g)
  iter_unif h g f := by
    exact Quotient.inductionOn₂ g f fun g f => Silmaril.Proofs.SSA.UnconditionalConsequence.iter_unif h g f

end Silmaril.SSA.UnconditionalConsequence
