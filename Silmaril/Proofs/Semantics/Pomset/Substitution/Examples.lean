module

import Silmaril.Semantics.Pomset.Substitution.Thms
import Mathlib.Data.Fintype.EquivFin

/-! # Regressions for substitution through the public header -/

namespace Silmaril.Semantics.Pomset.Substitution.Examples

open CategoryTheory

-- The two levels of labels may differ, independently of the occurrence universe.
example (f : Unit → Pomset.{0} Type) (g : Type → Pomset.{0} Bool) (P : Pomset.{0} Unit) :
    (compIso f g).hom.app P = bindAssoc P f g := rfl

example (P : Pomset.{1} Unit) : unitIso.hom.app P = bindSingle P := rfl

-- The two occurrences of true receive separate copies of a parallel block.
def chain : Pomset.{0} Bool :=
  (single true).concat ((single false).concat (single true))

def blocks : Bool → Pomset.{0} Unit
  | true => (single ()).par (single ())
  | false => empty

example : (chain.bind blocks).lt ⟨.inl .unit, .inr .unit⟩ ⟨.inr (.inr .unit), .inl .unit⟩ :=
  Or.inl True.intro

example : ¬ (chain.bind blocks).lt ⟨.inl .unit, .inl .unit⟩ ⟨.inl .unit, .inr .unit⟩ :=
  fun h => h.elim id (fun ⟨_, h⟩ => h)

example : ¬ ∃ x : (chain.bind blocks).E, x.1 = .inr (.inl .unit) := by
  intro h
  obtain ⟨x⟩ := (exists_bind_event_iff chain blocks (.inr (.inl .unit))).mp h
  exact PEmpty.elim x

def stream : Pomset.{0} Bool := ofStream (fun _ => false)

-- Erasing an infinite left operand changes whether the right operand survives.
example : ¬ Nonempty (Pomset.Iso ((stream.seq (single true)).bind blocks)
    ((stream.bind blocks).seq ((single true).bind blocks))) := by
  rintro ⟨i⟩
  have hinf : ¬ Finite stream.E := Infinite.not_finite (α := ULift.{0} Nat)
  have : IsEmpty (stream.bind blocks).E := ⟨fun x => PEmpty.elim x.2⟩
  have j := bindCongr (seqOfInfinite stream (single true) hinf)
    (fun a => Pomset.Iso.refl (blocks a))
  have right : ((stream.bind blocks).seq ((single true).bind blocks)).E :=
    ⟨.inr ⟨.unit, .inl .unit⟩, Or.inr inferInstance⟩
  exact isEmptyElim (j.toEquiv (i.toEquiv.symm right))

-- An infinite block before a surviving event makes that event's past infinite.
def pair : Pomset.{0} Bool := (single false).concat (single true)

def grow : Bool → Pomset.{0} Bool
  | false => stream
  | true => single true

example : ¬ (pair.bind grow).FiniteHeight := by
  intro h
  have := ((finiteHeight_bind_iff pair grow).mp h).2 (.inr .unit) ⟨.unit⟩
  let first : pair.below (.inr .unit) := ⟨.inl .unit, True.intro⟩
  have : Finite stream.E :=
    Finite.of_injective (fun x => (⟨first, x⟩ : Σ i : pair.below (.inr .unit), (grow (pair.label i)).E))
      (fun _ _ h => by cases h; rfl)
  exact Infinite.not_finite (α := ULift.{0} Nat) this

end Silmaril.Semantics.Pomset.Substitution.Examples
