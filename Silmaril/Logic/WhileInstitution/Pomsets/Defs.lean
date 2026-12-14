module

public import Silmaril.Logic.Institution.Observational.Sentence
public import Silmaril.Logic.Pomset.Defs

/-! # Pomset observations for program comparisons -/

@[expose] public section

namespace Silmaril.Logic.WhileInstitution.Pomsets

open Semantics

universe u v w
variable {P : Type*} {L : Type v} {K : Type w}

/-- Admit exactly the tests isomorphic to some member of the raw language. -/
def observe (D : P → Set (Pomset.{u} L)) (p : P) : Set (Pomset.{u} L) :=
  (Pomset.generate (D p)).val

/-- Change the labels of the raw outcomes, keeping their occurrences and order. -/
def relabel (f : L → K) (D : P → Set (Pomset.{u} L)) (p : P) : Set (Pomset.{u} K) :=
  Pomset.relabel f '' D p

end Silmaril.Logic.WhileInstitution.Pomsets
