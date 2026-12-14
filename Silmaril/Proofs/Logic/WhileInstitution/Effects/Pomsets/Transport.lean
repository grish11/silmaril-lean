module

public import Silmaril.Logic.WhileInstitution.Effects.Pomsets.Defs
public import Silmaril.Logic.WhileInstitution.Pomsets.Thms

/-! # Transport of decoded occurrences and quantified observations -/

public section

namespace Silmaril.Proofs.Logic.WhileInstitution.Effects.Pomsets

open Silmaril.Semantics Silmaril.Logic.WhileInstitution.Effects
open Silmaril.Logic.WhileInstitution.Effects.Pomsets
open Silmaril.Logic.WhileInstitution.Pomsets (observe)

variable {L : Type*} {T R : Type} {decode : L → Option (Access T R)}
variable {P Q : Pomset.{0} L} {x : R} {k : Kind}

theorem event_injective : Function.Injective (Occurrence.event (decode := decode) (P := P)) := by
  rintro ⟨e, a, ha⟩ ⟨_, b, hb⟩ rfl
  have : a = b := Option.some.inj (ha.symm.trans hb)
  cases this
  rfl

theorem concurrent_iff (e d : Occurrence decode P) :
    (execution decode P).Concurrent e d ↔
      e.access.thread ≠ d.access.thread ∧ P.Incomparable e.event d.event := by
  constructor
  · rintro ⟨ht, he, hd⟩
    have hn : e.event ≠ d.event := fun h => ht (congrArg (·.access.thread) (event_injective h))
    exact ⟨ht, fun h => h.elim hn he, fun h => h.elim hn.symm hd⟩
  · rintro ⟨ht, he, hd⟩
    exact ⟨ht, fun h => he (.inr h), fun h => hd (.inr h)⟩

private def transfer (i : P.Iso Q) (e : Occurrence decode P) : Occurrence decode Q :=
  ⟨i.toEquiv e.event, e.access, by rw [i.label_eq]; exact e.decoded⟩

theorem accesses_forward (i : P.Iso Q) :
    (execution decode P).Accesses k x → (execution decode Q).Accesses k x :=
  fun ⟨e, hk, hx⟩ => ⟨transfer i e, hk, hx⟩

theorem race_forward (i : P.Iso Q) :
    (execution decode P).Race x → (execution decode Q).Race x := by
  rintro ⟨e, d, conflict, ht, he, hd⟩
  exact ⟨transfer i e, transfer i d, conflict, ht,
    fun h => he ((i.lt_iff _ _).mp h), fun h => hd ((i.lt_iff _ _).mp h)⟩

variable {C : Type*} (D : C → Set (Pomset.{0} L)) (p : C)
variable {test : Pomset.{0} L → Prop}

theorem exists_observe (h : ∀ {P Q}, Pomset.Iso P Q → (test P ↔ test Q)) :
    (∃ Q ∈ observe D p, test Q) ↔ ∃ P ∈ D p, test P :=
  ⟨fun ⟨_, ⟨P, hP, ⟨i⟩⟩, hQ⟩ => ⟨P, hP, (h i).mpr hQ⟩,
   fun ⟨P, hP, t⟩ => ⟨P, ⟨P, hP, ⟨.refl P⟩⟩, t⟩⟩

theorem forall_observe (h : ∀ {P Q}, Pomset.Iso P Q → (test P ↔ test Q)) :
    (∀ Q ∈ observe D p, test Q) ↔ ∀ P ∈ D p, test P :=
  ⟨fun m P hP => m P ⟨P, hP, ⟨.refl P⟩⟩,
   fun m _ ⟨P, hP, ⟨i⟩⟩ => (h i).mp (m P hP)⟩

theorem footprint_observe :
    footprint (execution decode) (· ∈ observe D p) = footprint (execution decode) (· ∈ D p) := by
  funext t k x
  apply propext
  constructor
  · rintro ⟨_, ⟨P, hP, ⟨i⟩⟩, e, ht, hk, hx⟩
    exact ⟨P, hP, transfer i.symm e, ht, hk, hx⟩
  · rintro ⟨P, hP, he⟩
    exact ⟨P, ⟨P, hP, ⟨.refl P⟩⟩, he⟩

end Silmaril.Proofs.Logic.WhileInstitution.Effects.Pomsets
