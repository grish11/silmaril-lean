module

public import Silmaril.Logic.WhileInstitution.Defs
public import Silmaril.Logic.Institution.Faithful

/-! # Extending observation assignments and detecting collisions -/

public section

namespace Silmaril.Proofs.Logic.WhileInstitution

open CategoryTheory Silmaril.Logic.WhileInstitution
open Silmaril.Logic.Institution.Observational (Sentence)

universe u v u' v' w o

variable {Sign : Type u} [Category.{v} Sign] {Sign' : Type u'} [Category.{v'} Sign']
  {P : Sign ⥤ Type w} {Q : Sign' ⥤ Type w}
  (O : Type o) (Φ : Sign ⥤ Sign') (encode : P ⟶ Φ ⋙ Q)

theorem modelExpansive_of_injective (h : ∀ S, Function.Injective (encode.app S)) :
    (comorphism O Φ encode).ModelExpansive := by
  intro S M
  change Model P O S at M
  let N : Model Q O (Φ.obj S) :=
    fun q => {o | ∃ p, encode.app S p = q ∧ o ∈ M p}
  refine ⟨N, ?_⟩
  change (fun p => N (encode.app S p)) = M
  funext p
  apply Set.ext
  intro o
  constructor
  · rintro ⟨p', he, ho⟩
    exact h S he ▸ ho
  · exact fun ho => ⟨p, rfl, ho⟩

theorem injective_of_faithful [Nonempty O] (h : (comorphism O Φ encode).Faithful) :
    ∀ S, Function.Injective (encode.app S) := by
  intro S a b hab
  have valid := h S ∅ (Sentence.eq a b) (by
    intro N _
    change Model Q O (Φ.obj S) at N
    exact congrArg N hab)
  let M : Model P O S := fun p => {_o | a = p}
  have eqSets : M a = M b := valid M (fun _ he => False.elim he)
  obtain ⟨x⟩ := ‹Nonempty O›
  have hx : x ∈ M a := rfl
  have hx' : x ∈ M b := eqSets ▸ hx
  exact hx'

end Silmaril.Proofs.Logic.WhileInstitution
