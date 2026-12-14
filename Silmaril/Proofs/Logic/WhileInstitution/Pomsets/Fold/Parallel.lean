module

public import Silmaril.Logic.WhileInstitution.Pomsets.Fold.Defs
public import Silmaril.Logic.WhileInstitution.Pomsets.Thms

public section

namespace Silmaril.Proofs.Logic.WhileInstitution.Pomsets

open Silmaril.Logic.WhileInstitution.Pomsets Silmaril.Semantics
open Silmaril.Logic.Institution.Observational (Sentence)
open While.Syntax (PCmd)

universe e

variable {A G L : Type*} (skip : Set (Pomset.{e} L))
  (atom : A → Set (Pomset.{e} L)) (guard : G → Bool → Set (Pomset.{e} L))

theorem par_comm (p q : PCmd A G) :
    Sentence.Holds (parModel skip atom guard) (.eq (.par p q) (.par q p)) := by
  have swap (a b : PCmd A G) :
      Sentence.Holds (parModel skip atom guard) (.le (.par a b) (.par b a)) := by
    apply (holds_le_iff _ _ _).mpr
    rintro _ ⟨T, hT, U, hU, rfl⟩
    exact ⟨_, ⟨U, hU, T, hT, rfl⟩, ⟨Pomset.parComm U T⟩⟩
  exact Set.Subset.antisymm (swap p q) (swap q p)

end Silmaril.Proofs.Logic.WhileInstitution.Pomsets
