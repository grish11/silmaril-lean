module

public import Silmaril.Logic.WhileInstitution.Pomsets.Defs
public import Silmaril.Logic.Pomset.Thms

public section

namespace Silmaril.Proofs.Logic.WhileInstitution.Pomsets

open Silmaril.Semantics Silmaril.Logic.Pomset Silmaril.Logic.WhileInstitution.Pomsets
open Silmaril.Logic.Institution.Observational (Sentence)

universe u v w
variable {P : Type*} {L : Type v} {K : Type w}

theorem holds_of_raw (D : P → Set (Pomset.{u} L)) (φ : Sentence P) :
    Sentence.Holds D φ → Sentence.Holds (observe D) φ := by
  cases φ with
  | eq p q => exact fun h => congrArg (fun B => (generate B).val) h
  | le p q =>
    intro h
    apply (generate_le_iff (D p) (generate (D q))).mpr
    exact Set.Subset.trans h ((generate_le_iff _ _).mp le_rfl)

theorem observe_relabel (f : L → K) (D : P → Set (Pomset.{u} L)) (p : P) :
    observe (relabel f D) p = (image f (generate (D p))).val := by
  have h (B : Behaviour.{u} K) :
      generate (relabel f D p) ≤ B ↔ image f (generate (D p)) ≤ B := by
    rw [image_gc f, generate_le_iff, generate_le_iff]
    exact Set.image_subset_iff
  exact congrArg Subtype.val (le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl))

theorem holds_relabel (f : L → K) (D : P → Set (Pomset.{u} L)) (φ : Sentence P) :
    Sentence.Holds (observe D) φ → Sentence.Holds (observe (relabel f D)) φ := by
  cases φ <;> simp only [Sentence.Holds, observe_relabel]
  · exact fun h => congrArg (fun B => (image f B).val) (Subtype.ext h)
  · exact fun h => (image_gc f).monotone_l h

theorem holds_relabel_iff (f : L → K) (hf : Function.Injective f)
    (D : P → Set (Pomset.{u} L)) (φ : Sentence P) :
    Sentence.Holds (observe (relabel f D)) φ ↔ Sentence.Holds (observe D) φ := by
  refine ⟨?_, holds_relabel f D φ⟩
  have recover (p : P) : Pomset.relabel f ⁻¹' observe (relabel f D) p = observe D p := by
    rw [observe_relabel]
    exact congrArg Subtype.val (reduct_image f hf (generate (D p)))
  cases φ <;> simp only [Sentence.Holds, ← recover]
  · exact congrArg (Set.preimage (Pomset.relabel f))
  · exact Set.preimage_mono

theorem collision (f : L → K) {x y : L} (hne : x ≠ y) (h : f x = f y) :
    let D : L → Set (Pomset.{u} L) := fun a => {Pomset.single a}
    Sentence.Holds (observe (relabel f D)) (.eq x y) ∧
      ¬ Sentence.Holds (observe D) (.le x y) := by
  intro D
  constructor
  · apply holds_of_raw
    simp only [Sentence.Holds, relabel, D, Set.image_singleton]
    change {Pomset.single (f x)} = ({Pomset.single (f y)} : Set (Pomset.{u} K))
    rw [h]
  · intro hle
    have hx : Pomset.single x ∈ observe D x := ⟨_, rfl, ⟨Pomset.Iso.refl _⟩⟩
    obtain ⟨_, rfl, ⟨i⟩⟩ := hle hx
    exact hne (i.label_eq PUnit.unit)

end Silmaril.Proofs.Logic.WhileInstitution.Pomsets
