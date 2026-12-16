module

public import Silmaril.SSA.UnconditionalConsequence.Rewrite
import Silmaril.Proofs.SSA.UnconditionalConsequence.Terminating
import Silmaril.Proofs.SSA.UnconditionalConsequence.Divergence

/-! # Representation detects equality after pullback along points -/

public section

namespace Silmaril.Proofs.SSA.UnconditionalConsequence

open CategoryTheory MonoidalCategory CartesianMonoidalCategory _root_.SSA
open Silmaril.SSA.UnconditionalConsequence Scan

universe u
variable {D A B : Type u} (K : IndexedElgotFreyd.{u} (Type u)) (start : D → A) (δ : A → B ⊕ A)

open Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage

theorem pointwise (d : D) : point K d (repeated K start δ) = point K d (once K start δ) := by
  by_cases h : ∃ b, Exits δ (start d) b
  · exact terminating K start δ d h.choose_spec
  · exact divergent K start δ d h

theorem represented (r : Representation K.toIndexedFreyd) :
    repeated K start δ = once K start δ := by
  apply r.encode_injective
  apply ConcreteCategory.hom_ext
  intro d
  have h := congrArg r.encode (pointwise K start δ d)
  rw [point, point, r.encode_reidx, r.encode_reidx] at h
  exact congrArg (fun f : PUnit.{u+1} ⟶ r.obj B => f .unit) h

end Silmaril.Proofs.SSA.UnconditionalConsequence
