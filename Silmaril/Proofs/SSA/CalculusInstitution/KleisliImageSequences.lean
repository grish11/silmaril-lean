module

public import Silmaril.SSA.CalculusInstitution.KleisliImageSequences

public section

namespace Silmaril.Proofs.SSA.CalculusInstitution.KleisliImage

open CategoryTheory
open _root_.SSA (IndexedElgotFreyd Distributive)
open Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage

universe u v w
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  (E : IndexedElgotFreyd.{w} V) {Δ A : V}

theorem unrepresented (x y : E.Hom Δ A) (h : x ≠ y) :
    ¬ (computations (sequences E).toIndexedFreyd A).IsRepresentable := by
  rintro ⟨B, ⟨r⟩⟩
  let g : Stationary (E.Hom B A) := r.homEquiv (𝟙 B)
  obtain ⟨n, c, hc⟩ := g.property
  let s := Stationary.spike n x y
  let u : Δ ⟶ B := r.homEquiv.symm s
  have k : s = Stationary.map (E.reidx u) g := by
    have t := r.homEquiv_comp u (𝟙 B)
    rw [Category.comp_id] at t
    exact (r.homEquiv.apply_symm_apply s).symm.trans t
  have e : s.val n = s.val (n + 1) := by
    rw [k]
    exact congrArg (E.reidx u) ((hc n (le_refl n)).trans (hc (n + 1) (Nat.le_succ n)).symm)
  apply h
  simpa [s, Stationary.spike] using e

end Silmaril.Proofs.SSA.CalculusInstitution.KleisliImage
