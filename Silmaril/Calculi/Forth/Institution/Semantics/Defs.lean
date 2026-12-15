module

public import Silmaril.Calculi.Forth.Institution.Observed.Thms
public import Silmaril.Calculi.Forth.Denotation.Thms
public import Silmaril.Calculi.ForspCategory.Observation.Defs

/-! # Monadic and recursive interpretations of the Forth program category -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Institution

open CategoryTheory Effects Denotation Elgot

universe v
variable (X : Alphabet) {W : Type} {m : Type → Type v} [Monad m] [LawfulMonad m]

/-- Extend a successful-input computation to all replies by propagating
each error unchanged. Kleisli composition then implements Forth sequencing. -/
def kleisli (eval : List X.Word → Store X.Atom W → m (Reply X.Atom W))
    (empty : ∀ s, eval [] s = pure (.ok s))
    (append : ∀ p q s, eval (p ++ q) s = eval p s >>= after (eval q)) :
    Programs X ⥤ KleisliCat m :=
  interpret X (KleisliCat.mk m (Reply X.Atom W)) (fun ws => after (eval ws))
    (funext fun | .ok s => empty s | .error _ _ => rfl)
    (fun p q => funext fun
      | .ok s => append p q s
      | .error e s => (pure_bind (Reply.error e s) (after (eval q))).symm)

/-- Once calls have meanings, only the ordinary monad laws are needed. -/
def monadicSemantics (test : X.Atom → Bool) (h : HandlerM m X.Atom X.Op W)
    (call : HandlerM m X.Atom X.Name W) : Programs X ⥤ KleisliCat m :=
  kleisli X (block test h call) (fun _ => rfl) (block_append test h call)

variable [Iterate m] [LawfulElgotMonad m] (rules : Rules X.Atom X.Name X.Op)
variable (h : HandlerM m X.Atom X.Op W)

/-- Complete iteration solves calls into the given recursive dictionary. -/
def elgotSemantics : Programs X ⥤ KleisliCat m :=
  kleisli X (code rules h) (code_nil rules h) (code_append rules h)

theorem elgot_eq_monadic :
    elgotSemantics X rules h = monadicSemantics X rules.test h (calls rules h) :=
  Functor.hext (fun _ => rfl)
    (fun _ _ ws => heq_of_eq (congrArg after (code_block rules h ws)))

theorem elgot_ok (ws : List X.Word) (s : Store X.Atom W) :
    (elgotSemantics X rules h).map (arrow ws) (.ok s) = code rules h ws s := rfl

theorem elgot_error (ws : List X.Word) (e : Fault) (s : Store X.Atom W) :
    (elgotSemantics X rules h).map (arrow ws) (.error e s) = pure (.error e s) := rfl

abbrev Open (X : Alphabet) (W : Type) : Type → Type 1 := ITree.Tree (Event X.Atom X.Op W)

/-- The handler exposes requests with every possible reply continuation. -/
noncomputable def treeSemantics : Programs X ⥤ KleisliCat (Open X W) :=
  elgotSemantics X rules request

/-- Interpret open requests in the chosen Elgot monad, including infinite paths. -/
noncomputable def foldHom : ForspElgot.IterHom (Open X W) m :=
  let F := ITree.Interpret.foldHom (E := Event X.Atom X.Op W) (m := m) (eventHandler h)
  ⟨F.map, F.map_pure, F.map_bind, F.map_iter⟩

noncomputable def foldFunctor : KleisliCat (Open X W) ⥤ KleisliCat m :=
  (foldHom X h).kleisli

/-- Exact support of a lawful monad sends Kleisli composition to relational
composition. The support alone makes no claim about iteration. -/
def supportFunctor {n : Type → Type v} [Monad n] [LawfulMonad n]
    (O : Support n) : KleisliCat n ⥤ RelCat :=
  ForspCategory.relationsOf O.returns O.pure_iff O.bind_iff

variable (spec : PrimSpec X.Atom X.Op W)

/-- Full finite relations with an absorbing fault, obtained from powerset iteration. -/
def relationalSemantics : Programs X ⥤ RelCat :=
  elgotSemantics X rules (relational spec) ⋙ supportFunctor support

namespace Model

variable {X} (M : Model X System.sig)

abbrev Handler (m : Type → Type v) := HandlerM m M.target.sig.Atom M.target.sig.Op M.target.World

def elgotFunctor (handle : M.Handler m) : Programs X ⥤ KleisliCat m :=
  M.semantics (elgotSemantics M.target.sig M.target.rules handle)

noncomputable def treeFunctor : Programs X ⥤ KleisliCat (Open M.target.sig M.target.World) :=
  M.elgotFunctor request

def finiteFunctor : Programs X ⥤ RelCat :=
  M.semantics (relationalSemantics M.target.sig M.target.rules M.target.spec)

end Model
end Silmaril.Calculi.Forth.Institution
