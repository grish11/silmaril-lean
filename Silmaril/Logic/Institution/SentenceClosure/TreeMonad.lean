module

public import Silmaril.Logic.Institution.SentenceClosure.Embeddings
public import Silmaril.Logic.Institution.SentenceClosure.Monad

/-!
# Indexed positive tree monads

For fixed branching level `i`, storing an index type in `Type i` requires
level `i+1`. On atoms in `Type (max u (i+1))` the tree functor therefore
preserves size. Grafting keeps each node's index, so the monad laws hold
as equalities of trees. The Mathlib monads are `treeSyntaxMonad.{u,i}.types`,
`treeSyntaxMonad.{u,i}.rooms` and `treeSyntaxMonad.{u,i}.coIns`.

`Family.flatten` forms dependent pairs of positions.
`Family.flatten_assoc` reindexes them and the singleton laws compare
ranges. These results give no strict monad on raw families. We make
no construction on unrestricted powersets.
-/

@[expose] public section

namespace Silmaril.Logic.Institution.SentenceClosure

open CategoryTheory
open Fragments (Positive)

universe u i

/-- Fix the branching level and use an atom universe closed under tree formation. -/
def treeSyntaxMonad : SyntaxMonad tree.{max u (i+1),i} where
  unit := atomTree
  mul := flattenTree
  left_unit := Tree.flatten_atom
  right_unit := Tree.flatten_map_atom
  assoc p := (Tree.flatten_assoc p).symm

namespace Tree

variable {α β : Type u}

@[simp] theorem ofPositive_atom (a : α) : ofPositive (.atom a) = (atom a : Tree.{u,i} α) := rfl

/-- Substitution commutes with the embedding even below the endofunctor universe. -/
theorem ofPositive_subst (f : α → Positive β) (p : Positive α) :
    ofPositive (p.map f).flatten = subst (ofPositive ∘ f) (ofPositive p : Tree.{u,i} α) := by
  rw [ofPositive_flatten, ofPositive_map, subst_map]

/-- On the closed universe, embed both layers before grafting. -/
theorem ofPositive_mul {X : Type (max u (i+1))} (p : Positive (Positive X)) :
    ofPositive p.flatten = flatten (ofPositive (p.map (ofPositive : Positive X → Tree.{_,i} X))) := by
  rw [ofPositive_flatten, ofPositive_map, flatten, subst_map, Function.id_comp]

end Tree

/-- The injective comparison of finite formulas with trees respects both monad operations. -/
def positiveTreeMonadHom : MonadHom positiveMonad treeSyntaxMonad.{u,i}.types where
  toNatTrans := positiveTree.{max u (i+1),i}.types
  app_η _ := rfl
  app_μ _ := by ext p; exact Tree.ofPositive_mul p

end Silmaril.Logic.Institution.SentenceClosure
