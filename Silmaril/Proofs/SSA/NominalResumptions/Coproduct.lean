module

public import Silmaril.SSA.NominalResumptions.Extension

@[expose] public section

namespace Silmaril.SSA.NominalResumptions

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits

namespace Proofs

open Calco2019
variable {A : Type} [DecidableEq A] {Fml : NomSet A} {T S : Total A}
  (R : Resumptions Fml T)

theorem extend_unique (h : T ⟶ S) (σ : nodes Fml ⟶ (underlying A).obj S) :
    ∃! k : extend R ⟶ S, embed R ≫ k = h ∧ step R ≫ (underlying A).map k = σ := by
  have := (initialEmpty A).hasInitial
  obtain ⟨k, ⟨hg, hb⟩, hu⟩ := Exception.freeExtension_total R T.property S σ h
  exact ⟨k, ⟨ObjectProperty.hom_ext _ hb, hg⟩, fun l hl =>
    hu l ⟨hl.2, congrArg InducedCategory.Hom.hom hl.1⟩⟩

variable [Infinite A]

theorem insertNodes_eq_iff (g : free Fml ⟶ S) (k : extend R ⟶ S) :
    insertNodes R ≫ k = g ↔ step R ≫ (underlying A).map k =
      generator Fml ≫ (underlying A).map g := by
  have e : generator Fml ≫ (underlying A).map (insertNodes R ≫ k) =
      step R ≫ (underlying A).map k := by
    rw [Functor.map_comp, ← Category.assoc, generator_insertNodes]
  constructor
  · intro h
    rw [← e, h]
  · intro h
    exact (freeOn Fml S (generator Fml ≫ (underlying A).map g)).unique (e.trans h) rfl

theorem desc_unique (h : T ⟶ S) (g : free Fml ⟶ S) :
    ∃! k : extend R ⟶ S, embed R ≫ k = h ∧ insertNodes R ≫ k = g := by
  simpa only [insertNodes_eq_iff] using extend_unique R h (generator Fml ≫ (underlying A).map g)

end Proofs
end Silmaril.SSA.NominalResumptions
