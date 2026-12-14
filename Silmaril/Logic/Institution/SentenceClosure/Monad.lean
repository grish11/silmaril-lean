module

public import Silmaril.Logic.Institution.SentenceClosure.Formula
public import Mathlib.CategoryTheory.Monad.Basic

/-!
# Monads from interpreted syntax

The unit and multiplication of a size-preserving syntax are comparisons.
Naturality and evaluation therefore travel with them. Three pointwise
equalities on forms suffice for the categorical laws on types, rooms and
institutions with comorphisms. The latter two lifts use the same sentence
maps and leave the signature and model components unchanged.

The positive formula instance uses equality of trees. It needs neither a
semantic quotient nor connectives in the underlying institution.
-/

@[expose] public section

namespace Silmaril.Logic.Institution.SentenceClosure

open CategoryTheory
open Fragments (Positive)

universe w u v m₁ m₂

/-- Strict substitution laws for an interpreted endofunctor. -/
structure SyntaxMonad (F : Syntax.{w,w}) where
  unit : Comparison (ofFragment Fragments.base) F
  mul : Comparison (F.comp F) F
  left_unit : ∀ {X : Type w} (p : F.Form X), mul.translate (unit.translate p) = p
  right_unit : ∀ {X : Type w} (p : F.Form X), mul.translate (F.map unit.translate p) = p
  assoc : ∀ {X : Type w} (p : F.Form (F.Form (F.Form X))),
    mul.translate (F.map mul.translate p) = mul.translate (mul.translate p)

namespace SyntaxMonad

variable {F : Syntax.{w,w}} (M : SyntaxMonad F)

/-- Forget the evaluation. -/
def types : CategoryTheory.Monad (Type w) where
  toFunctor := F.types
  η := M.unit.types
  μ := M.mul.types
  assoc _ := by ext p; exact M.assoc p
  left_unit _ := by ext p; exact M.left_unit p
  right_unit _ := by ext p; exact M.right_unit p

/-- Interpret forms with the valuation supplied by each model. -/
def rooms : CategoryTheory.Monad Room.{w,m₁,m₂} where
  toFunctor := F.rooms
  η := M.unit.rooms
  μ := M.mul.rooms
  assoc _ := Room.hom_ext (funext M.assoc) rfl
  left_unit _ := Room.hom_ext (funext M.left_unit) rfl
  right_unit _ := Room.hom_ext (funext M.right_unit) rfl

/-- Apply the room monad at every signature. -/
def coIns : CategoryTheory.Monad CoIns.{u,v,w,m₁,m₂} where
  toFunctor := F.coIns
  η := M.unit.coIns
  μ := M.mul.coIns
  assoc (A : Inst) := by
    refine Inst.CoHom.ext rfl ?_
    exact NatTrans.ext (funext fun S => M.rooms.assoc (A.I.obj S))
  left_unit (A : Inst) := by
    refine Inst.CoHom.ext rfl ?_
    exact NatTrans.ext (funext fun S => M.rooms.left_unit (A.I.obj S))
  right_unit (A : Inst) := by
    refine Inst.CoHom.ext rfl ?_
    exact NatTrans.ext (funext fun S => M.rooms.right_unit (A.I.obj S))

variable (A : Inst.{u,v,w,m₁,m₂})

theorem coIns_unit : M.coIns.η.app A = M.unit.coHom A := rfl

theorem coIns_mul : M.coIns.μ.app A = M.mul.coHom A := rfl

end SyntaxMonad

/-- Atom insertion and substitution in finite positive trees. -/
def positiveSyntaxMonad : SyntaxMonad positiveSyntax.{w} where
  unit := ofTranslation Fragments.atomPositive
  mul := flattenComparison
  left_unit := Positive.flatten_atom
  right_unit := Positive.flatten_map_atom
  assoc := Positive.flatten_assoc

/-- Free finite positive syntax with atoms as unit and substitution as multiplication. -/
def positiveMonad : CategoryTheory.Monad (Type w) := positiveSyntaxMonad.types

/-- The same laws hold for corridors, including their model functors. -/
def positiveRoomMonad : CategoryTheory.Monad Room.{w,m₁,m₂} := positiveSyntaxMonad.rooms

/-- On bundled institutions the laws hold as equalities of comorphisms. -/
def positiveCoInsMonad : CategoryTheory.Monad CoIns.{u,v,w,m₁,m₂} := positiveSyntaxMonad.coIns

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
