module

import Silmaril.Logic.WhileInstitution.Thms

/-! # Checks of the public WHILE comparison API -/

namespace Silmaril.Proofs.Logic.WhileInstitution.Examples

open CategoryTheory Silmaril.Logic.WhileInstitution
open Silmaril.Logic.Institution.Observational (Sentence)

/-- Use the inclusion of a type in its option type to test a natural
embedding over varying signatures without fixing any program syntax. -/
private def embed : 𝟭 (Type) ⟶ ofTypeFunctor Option where
  app _ := ↾some
  naturality _ _ _ := rfl

private theorem embeddingFaithful : (comorphism UInt8 (𝟭 (Type)) (Q := ofTypeFunctor Option) embed).Faithful :=
  faithful_of_injective _ _ _ (fun _ _ _ h => Option.some.inj h)

private def exactByte (b : UInt8) : Set UInt8 := {b}

private def blind (_ : Option UInt8) : Set UInt8 := ∅

/-- A faithful embedding can identify observations in a particular target
model even though the chosen source model distinguishes the inputs. -/
private theorem blindDoesNotReflect :
    Sentence.Holds blind ((Sentence.eq (0 : UInt8) 1).map (embed.app UInt8)) ∧
    ¬Sentence.Holds exactByte (.eq 0 1) := by
  refine ⟨rfl, fun h => ?_⟩
  have h01 : (0 : UInt8) = 1 := Set.singleton_injective h
  exact (by decide : (0 : UInt8) ≠ 1) h01

/-- The smaller set refines the larger, only in that direction. -/
private def outcomes (p : Bool) : Set UInt8 := if p then {7, 9} else {7}

private theorem strictRefinement : Sentence.Holds outcomes (.le false true) ∧
    ¬Sentence.Holds outcomes (.le true false) := by
  constructor
  · intro b hb
    exact Or.inl hb
  · intro h
    have bad : (9 : UInt8) = 7 := h (Or.inr rfl)
    exact (by decide : (9 : UInt8) ≠ 7) bad

/-- Both inputs can produce either Boolean if context is forgotten.
At any fixed context they produce different answers. -/
private def flip (c p : Bool) : Set Bool := {xor c p}

private theorem contextsDistinguish : (∀ p b, ∃ c, b ∈ flip c p) ∧
    ¬Sentence.Holds (contextual flip) (.eq false true) := by
  constructor
  · intro p b
    exact ⟨xor b p, by cases p <;> cases b <;> rfl⟩
  · intro h
    have bad := (contextual_eq_iff flip false true).1 h false
    exact Bool.false_ne_true (Set.singleton_injective bad)

end Silmaril.Proofs.Logic.WhileInstitution.Examples
