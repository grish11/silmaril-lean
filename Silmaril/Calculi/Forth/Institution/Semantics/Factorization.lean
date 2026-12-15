module

public import Silmaril.Calculi.Forth.Institution.Semantics.Defs

/-! # Factoring program semantics through open trees and observing executions -/

public section
namespace Silmaril.Calculi.Forth.Institution

open CategoryTheory Effects Denotation Elgot

universe v u
variable (X : Alphabet) {W : Type} (rules : Rules X.Atom X.Name X.Op)
variable {m : Type → Type v} [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]
variable (h : HandlerM m X.Atom X.Op W)

theorem map_append {C : Type*} [Category* C] (F : Programs X ⥤ C) (p q : List X.Word) :
    F.map (arrow (p ++ q)) = F.map (arrow p) ≫ F.map (arrow q) :=
  F.map_comp (arrow p) (arrow q)

theorem fold_arrow (ws : List X.Word) :
    (foldFunctor X h).map ((treeSemantics X rules).map (arrow ws)) =
      (elgotSemantics X rules h).map (arrow ws) :=
  funext fun
    | .ok s => fold_code rules h ws s
    | .error e s => ITree.Interpret.fold_ret (eventHandler h) (Reply.error e s)

/-- Factorization in every lawful complete Elgot monad, with no termination premise. -/
theorem treeSemantics_fold :
    treeSemantics X rules ⋙ foldFunctor X h = elgotSemantics X rules h :=
  Functor.hext (fun _ => rfl) (fun _ _ f => heq_of_eq (fold_arrow X rules h f))

variable {n : Type → Type u} [Monad n] [LawfulMonad n] [Iterate n] [LawfulElgotMonad n]
variable (φ : ForspElgot.IterHom m n)

theorem map_arrow (ws : List X.Word) :
    φ.kleisli.map ((elgotSemantics X rules h).map (arrow ws)) =
      (elgotSemantics X rules (fun p s => φ.map (h p s))).map (arrow ws) :=
  funext fun
    | .ok s => map_code φ h rules ws s
    | .error e s => φ.map_pure (Reply.error e s)

/-- Change primitive effects before or after interpreting the program category. -/
theorem elgotSemantics_map :
    elgotSemantics X rules h ⋙ φ.kleisli = elgotSemantics X rules (fun p s => φ.map (h p s)) :=
  Functor.hext (fun _ => rfl) (fun _ _ f => heq_of_eq (map_arrow X rules h φ f))

variable (spec : PrimSpec X.Atom X.Op W)

theorem relational_ok (ws : List X.Word) (s : Store X.Atom W) (o : Reply X.Atom W) :
    (.ok s, o) ∈ ((relationalSemantics X rules spec).map (arrow ws)).rel ↔
      Exec rules spec (.start ws s.stack s.world) o :=
  mem_code rules spec ws s o

theorem relational_error (ws : List X.Word) (e : Fault) (s : Store X.Atom W) (o : Reply X.Atom W) :
    (.error e s, o) ∈ ((relationalSemantics X rules spec).map (arrow ws)).rel ↔
      Reply.error e s = o :=
  support.pure_iff _ _

theorem tree_arrow_observed (ws : List X.Word) :
    (supportFunctor (treeSupport spec)).map ((treeSemantics X rules).map (arrow ws)) =
      (relationalSemantics X rules spec).map (arrow ws) :=
  RelCat.Hom.ext _ _ (Set.ext fun
    | (.ok s, o) => returns_iff.trans (relational_ok X rules spec ws s o).symm
    | (.error e s, o) => returns_ret.trans (relational_error X rules spec ws e s o).symm)

/-- The two support functors agree on every program, including on fault inputs. -/
theorem treeSemantics_observed :
    treeSemantics X rules ⋙ supportFunctor (treeSupport spec) = relationalSemantics X rules spec :=
  Functor.hext (fun _ => rfl) (fun _ _ f => heq_of_eq (tree_arrow_observed X rules spec f))

/-- A support test preserving iteration and agreeing on primitives recovers
the relational functor even when the source effects have richer behavior. -/
theorem elgotSemantics_observed (ψ : ForspElgot.IterHom m SetM)
    (agree : (fun p s => ψ.map (h p s)) = relational spec) :
    (elgotSemantics X rules h ⋙ ψ.kleisli) ⋙ supportFunctor support =
      relationalSemantics X rules spec := by
  rw [elgotSemantics_map, agree]
  rfl

namespace Model

variable {X} (M : Model X System.sig)

theorem finite_iff_rel (ws : List X.Word) (s : M.target.Store) (o : M.target.Reply) :
    (s, o) ∈ M.behavior finite ws ↔ (.ok s, o) ∈ (M.finiteFunctor.map (arrow ws)).rel :=
  (relational_ok M.target.sig M.target.rules M.target.spec (Alphabet.mapCode M.names ws) s o).symm

theorem finite_error (ws : List X.Word) (e : Fault) (s : M.target.Store) (o : M.target.Reply) :
    (.error e s, o) ∈ (M.finiteFunctor.map (arrow ws)).rel ↔ Reply.error e s = o :=
  relational_error M.target.sig M.target.rules M.target.spec (Alphabet.mapCode M.names ws) e s o

theorem finite_iff_returns (ws : List X.Word) (s : M.target.Store) (o : M.target.Reply) :
    (s, o) ∈ M.behavior finite ws ↔ Returns M.target.spec (M.treeFunctor.map (arrow ws) (.ok s)) o :=
  returns_iff.symm

end Model
end Silmaril.Calculi.Forth.Institution
