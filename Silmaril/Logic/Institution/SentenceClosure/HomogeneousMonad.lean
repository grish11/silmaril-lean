module

public import Silmaril.Logic.Institution.SentenceClosure.Embeddings
public import Silmaril.Logic.Institution.SentenceClosure.Monad

/-!
# Strict monads for homogeneous conjunction and disjunction

Singleton and flattening satisfy the monad laws as equalities of lists,
finsets and sets. Each reading gives a `SyntaxMonad` with lifts to rooms
and institutions. Only the monads on types forget the choice of connective.

For indexed families, flattening reassociates dependent positions by
reindexing. We do not assert strict laws for those families.
-/

@[expose] public section
namespace Silmaril.Logic.Institution.SentenceClosure

open CategoryTheory
universe w

def listConjunctionSyntaxMonad : SyntaxMonad (ofFragment Fragments.conjunctions.{w}) where
  unit := ofTranslation Fragments.atomConjunction
  mul := ofTranslation Fragments.flattenConjunction
  left_unit _ := List.flatten_singleton
  right_unit := Fragments.flatten_map_singletons
  assoc _ := List.flatten_flatten.symm

def listDisjunctionSyntaxMonad : SyntaxMonad (ofFragment Fragments.disjunctions.{w}) where
  unit := ofTranslation Fragments.atomDisjunction
  mul := ofTranslation Fragments.flattenDisjunction
  left_unit := listConjunctionSyntaxMonad.left_unit
  right_unit := listConjunctionSyntaxMonad.right_unit
  assoc := listConjunctionSyntaxMonad.assoc

open scoped Classical in
noncomputable def finsetConjunctionSyntaxMonad :
    SyntaxMonad (ofFragment Fragments.finsetConjunctions.{w}) where
  unit := ofTranslation Fragments.atomFinsetConjunction
  mul := ofTranslation Fragments.flattenFinsetConjunction
  left_unit _ := Finset.singleton_biUnion
  right_unit s := @Fragments.biUnion_image_singletons _ _ (Classical.decEq _) s
  assoc s := (@Fragments.biUnion_assoc _ _ (Classical.decEq _) s).symm

noncomputable def finsetDisjunctionSyntaxMonad :
    SyntaxMonad (ofFragment Fragments.finsetDisjunctions.{w}) where
  unit := ofTranslation Fragments.atomFinsetDisjunction
  mul := ofTranslation Fragments.flattenFinsetDisjunction
  left_unit := finsetConjunctionSyntaxMonad.left_unit
  right_unit := finsetConjunctionSyntaxMonad.right_unit
  assoc := finsetConjunctionSyntaxMonad.assoc

def setConjunctionSyntaxMonad : SyntaxMonad setConjunctions.{w} where
  unit := atomSetConjunction
  mul := unionConjunction
  left_unit := Set.sUnion_singleton
  right_unit := sUnion_singletons
  assoc s := (sUnion_assoc s).symm

def setDisjunctionSyntaxMonad : SyntaxMonad setDisjunctions.{w} where
  unit := atomSetDisjunction
  mul := unionDisjunction
  left_unit := setConjunctionSyntaxMonad.left_unit
  right_unit := setConjunctionSyntaxMonad.right_unit
  assoc := setConjunctionSyntaxMonad.assoc

/-! ## Monad morphisms on the underlying types -/

open scoped Classical

/-- Forget order and repetitions. The quotient preserves singleton and flattening. -/
noncomputable def listFinsetMonadHom :
    MonadHom listConjunctionSyntaxMonad.{w}.types finsetConjunctionSyntaxMonad.types where
  toNatTrans := (ofTranslation Fragments.conjunctionFinset).types
  app_η _ := rfl
  app_μ X := by
    ext xs
    -- The bundled quotient decides equality classically, also on the outer layer.
    have h := Fragments.flatten_toFinset (A := X) xs
    rwa [Subsingleton.elim (Finset.decidableEq (α := X)) (Classical.decEq (Finset X))] at h

/-- Include finite sets among all sets, sending finite union to set union. -/
noncomputable def finsetSetMonadHom :
    MonadHom finsetConjunctionSyntaxMonad.{w}.types setConjunctionSyntaxMonad.types where
  toNatTrans := finsetSetConjunction.types
  app_η _ := by ext x; exact Finset.coe_singleton x
  app_μ X := by
    ext ss
    exact (coe_biUnion_id (α := X) ss).trans (congrArg Set.sUnion Finset.coe_image.symm)

/-- The same morphisms on types underlie the corresponding disjunction comparisons. -/
theorem listFinsetMonadHom_disjunction :
    (listFinsetMonadHom.{w} : MonadHom listDisjunctionSyntaxMonad.types
      finsetDisjunctionSyntaxMonad.types).toNatTrans =
        (ofTranslation Fragments.disjunctionFinset).types := rfl

theorem finsetSetMonadHom_disjunction :
    (finsetSetMonadHom.{w} : MonadHom finsetDisjunctionSyntaxMonad.types
      setDisjunctionSyntaxMonad.types).toNatTrans = finsetSetDisjunction.types := rfl

end Silmaril.Logic.Institution.SentenceClosure
