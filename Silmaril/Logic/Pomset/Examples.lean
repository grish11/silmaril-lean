module

import Silmaril.Logic.Pomset.Thms

/-! # Order, multiplicity and label collisions under reduct -/

namespace Silmaril.Logic.Pomset.Examples

open CategoryTheory Semantics

/-- A test passes if it contains a strictly ordered pair of occurrences. -/
def ordered : Behaviour.{0} Unit :=
  ⟨{P | ∃ a b, P.lt a b}, fun i ⟨a, b, h⟩ =>
    ⟨i.toEquiv a, i.toEquiv b, (i.lt_iff a b).mpr h⟩⟩

def collapse : Bool → Unit := fun _ => ()

example : institution.Sat Bool (reduct collapse ordered)
    (Pomset.concat (Pomset.single false) (Pomset.single true)) :=
  ⟨.inl PUnit.unit, .inr PUnit.unit, True.intro⟩

example : ¬ institution.Sat Bool (reduct collapse ordered)
    (Pomset.par (Pomset.single false) (Pomset.single true)) := by
  rintro ⟨a, b, h⟩
  cases a <;> cases b <;> exact h

example : ¬ institution.Sat Bool (reduct collapse ordered) Pomset.empty :=
  fun ⟨a, _, _⟩ => PEmpty.elim a

/-- The reduct of one singleton isomorphism class admits both source labels. -/
def one : Behaviour.{0} Bool :=
  reduct collapse (generate {Pomset.single ()})

example (b : Bool) : institution.Sat Bool one (Pomset.single b) :=
  ⟨_, rfl, ⟨Pomset.Iso.refl _⟩⟩

example : ¬ institution.Sat Bool one (Pomset.par (Pomset.single true) (Pomset.single true)) := by
  rintro ⟨_, rfl, ⟨i⟩⟩
  have h := i.toEquiv.symm.injective (a₁ := .inl PUnit.unit) (a₂ := .inr PUnit.unit) rfl
  cases h

/-- Consequence need not reflect through a collision. -/
example : ¬ (institution.{0, 0}.room Bool).Entails {Pomset.single false} (Pomset.single true) := by
  intro h
  obtain ⟨_, rfl, ⟨i⟩⟩ := (entails_iff _ _).mp h
  exact Bool.noConfusion (i.label_eq PUnit.unit)

example : (institution.{0, 0}.room Unit).Entails
    (Pomset.relabel collapse '' {Pomset.single false}) (Pomset.relabel collapse (Pomset.single true)) :=
  fun _ h => h _ ⟨_, rfl, rfl⟩

/-- The bundled signature category can live above the event universe. -/
example (f : Type ⟶ Type) (B : Behaviour.{0} Type) (P : Pomset.{0} Type) :
    institution.Sat Type B (Pomset.relabel f P) ↔ institution.Sat Type (reduct f B) P :=
  institution.{0, 1}.satisfaction f B P

/-- Unbundled label maps can also cross universes with large event carriers. -/
example (f : Unit → Type) (B : Behaviour.{1} Type) (P : Pomset.{1} Unit) :
    institution.Sat Type B (Pomset.relabel f P) ↔ institution.Sat Unit (reduct f B) P :=
  sat_relabel f B P

end Silmaril.Logic.Pomset.Examples
