module

public import Silmaril.Logic.Institution.SentenceClosure.Formula
public import Mathlib.CategoryTheory.Monad.Basic

/-!
# The positive formula monad

On types, the monad acts on raw trees. On rooms, it additionally interprets
the trees at each model. Postcomposition of an institution's room functor
with this second monad keeps every signature, model and reduct. Its unit
and multiplication have the components of the monad on types as their
sentence maps. These pointwise laws also give a monad on `CoIns`, the
category with institution comorphisms as arrows. No interpretation of compound formulas as base sentences
or identification of semantically equivalent trees is assumed.
-/

@[expose] public section

namespace Silmaril.Logic.Institution.SentenceClosure

open CategoryTheory
open Fragments (Positive)

universe w u v m₁ m₂

/-- Free finite positive syntax with atoms as unit and substitution as multiplication. -/
def positiveMonad : CategoryTheory.Monad (Type w) where
  toFunctor := positiveSyntax.types
  η := (ofTranslation Fragments.atomPositive).types
  μ := flattenComparison.types
  assoc _ := by ext p; exact Positive.flatten_assoc p
  left_unit _ := by ext p; exact Positive.flatten_atom p
  right_unit _ := by ext p; exact Positive.flatten_map_atom p

/-- The same laws hold for corridors, including their model functors. -/
def positiveRoomMonad : CategoryTheory.Monad Room.{w,m₁,m₂} where
  toFunctor := positiveSyntax.rooms
  η := (ofTranslation Fragments.atomPositive).rooms
  μ := flattenComparison.rooms
  assoc _ := Room.hom_ext (funext Positive.flatten_assoc) rfl
  left_unit _ := Room.hom_ext (funext Positive.flatten_atom) rfl
  right_unit _ := Room.hom_ext (funext Positive.flatten_map_atom) rfl

/-- On bundled institutions the laws hold as equalities of comorphisms. -/
def positiveCoInsMonad : CategoryTheory.Monad CoIns.{u,v,w,m₁,m₂} where
  toFunctor := positiveSyntax.coIns
  η := (ofTranslation Fragments.atomPositive).coIns
  μ := flattenComparison.coIns
  assoc (A : Inst) := by
    refine Inst.CoHom.ext rfl ?_
    exact NatTrans.ext (funext fun S => positiveRoomMonad.assoc (A.I.obj S))
  left_unit (A : Inst) := by
    refine Inst.CoHom.ext rfl ?_
    exact NatTrans.ext (funext fun S => positiveRoomMonad.left_unit (A.I.obj S))
  right_unit (A : Inst) := by
    refine Inst.CoHom.ext rfl ?_
    exact NatTrans.ext (funext fun S => positiveRoomMonad.right_unit (A.I.obj S))

variable (A : Inst.{u,v,w,m₁,m₂}) (S : A.Sign)

theorem positiveCoInsMonad_unit : positiveCoInsMonad.η.app A = positiveUnit A := rfl

theorem positiveCoInsMonad_mul : positiveCoInsMonad.μ.app A = positiveMul A := rfl

theorem positive_institution :
    (positiveSyntax.inst A).I = A.I ⋙ positiveRoomMonad.toFunctor := rfl

theorem positive_sentences :
    sentenceFunctor (positiveSyntax.inst A).I = sentenceFunctor A.I ⋙ positiveMonad.toFunctor :=
  positiveSyntax.sentenceFunctor_inst A

theorem positiveUnit_app :
    (positiveUnit A).ρ.app S = positiveRoomMonad.η.app (A.I.obj S) := rfl

theorem positiveMul_app :
    (positiveMul A).ρ.app S = positiveRoomMonad.μ.app (A.I.obj S) := rfl

theorem positiveUnit_sen (p : (A.I.obj S).Sen) :
    ((positiveUnit A).ρ.app S).sen p = positiveMonad.η.app (A.I.obj S).Sen p := rfl

theorem positiveMul_sen (p : Positive (Positive (A.I.obj S).Sen)) :
    ((positiveMul A).ρ.app S).sen p = positiveMonad.μ.app (A.I.obj S).Sen p := rfl

end Silmaril.Logic.Institution.SentenceClosure
