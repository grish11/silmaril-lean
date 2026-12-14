module

public import Silmaril.Calculi.Forth.Institution.Specification.Defs
public import Silmaril.Calculi.Forth.Institution.Open.Thms

/-! # Change of Forth specification and descent of semantics -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Institution.Specification

open CategoryTheory Elgot

variable {T : Type*} {sig : T → Alphabet} {B : Observation sig} {P Q R : Specification B}

theorem change_spec (f : P ⟶ Q) : P.project ⋙ change f = rename f.sig ⋙ Q.project :=
  P.lift_spec _ _

theorem change_id (P : Specification B) : change (𝟙 P) = 𝟭 P.CodeCategory := by
  apply CategoryTheory.Quotient.lift_unique'
  change rename (𝟙 P.sig) ⋙ P.project = P.project ⋙ 𝟭 _
  rw [rename_id, Functor.id_comp, Functor.comp_id]

theorem change_comp (f : P ⟶ Q) (g : Q ⟶ R) : change (f ≫ g) = change f ⋙ change g := by
  apply CategoryTheory.Quotient.lift_unique'
  change rename (f.sig ≫ g.sig) ⋙ R.project = rename f.sig ⋙ rename g.sig ⋙ R.project
  rw [rename_comp, Functor.assoc]

/-- Programs modulo the dialect's equations, functorially in the specification. -/
def categories (B : Observation sig) : Specification B ⥤ Cat.{0, 0} where
  obj P := Cat.of P.CodeCategory
  map f := (change f).toCatHom
  map_id P := congrArg Functor.toCatHom (change_id P)
  map_comp f g := congrArg Functor.toCatHom (change_comp f g)

instance (P : Specification finite) : Congruence P.equations :=
  P.congruence (fun M _ => M.finite_eq_append)

instance (P : Specification openTraces) : Congruence P.equations :=
  P.congruence (fun M _ => M.open_eq_append)

/-- A model of a finite-outcome specification interprets its quotient in relations. -/
def relations (P : Specification finite) (M : Model P.sig System.sig) (h : P.Accepts M) :
    P.CodeCategory ⥤ RelCat :=
  P.lift M.finiteFunctor (fun p q eq => (M.finite_eq_iff p q).mp (eq ⟨M⟩ h))

theorem relations_spec (P : Specification finite) (M : Model P.sig System.sig) (h : P.Accepts M) :
    P.project ⋙ P.relations M h = M.finiteFunctor := P.lift_spec _ _

theorem relations_reduct {P Q : Specification finite} (f : P ⟶ Q) (M : Model Q.sig System.sig)
    (h : Q.Accepts M) :
    P.relations (M.reduct f.sig) (accepts_reduct f M h) = change f ⋙ Q.relations M h := by
  apply CategoryTheory.Quotient.lift_unique'
  exact Model.semantics_reduct f.sig M (relationalSemantics M.target.sig M.target.rules M.target.spec)

universe v
variable {m : Type → Type v} [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]

/-- Open equations suffice for descent with any lawful Elgot handler. -/
def interpret (P : Specification openTraces) (M : Model P.sig System.sig) (h : P.Accepts M)
    (handler : M.Handler m) : P.CodeCategory ⥤ KleisliCat m :=
  P.lift (M.elgotFunctor handler) (fun _ _ eq => M.elgot_of_open_eq handler (eq ⟨M⟩ h))

theorem interpret_spec (P : Specification openTraces) (M : Model P.sig System.sig) (h : P.Accepts M)
    (handler : M.Handler m) :
    P.project ⋙ P.interpret M h handler = M.elgotFunctor handler := P.lift_spec _ _

theorem interpret_reduct {P Q : Specification openTraces} (f : P ⟶ Q) (M : Model Q.sig System.sig)
    (h : Q.Accepts M) (handler : M.Handler m) :
    P.interpret (M.reduct f.sig) (accepts_reduct f M h) handler = change f ⋙ Q.interpret M h handler := by
  apply CategoryTheory.Quotient.lift_unique'
  exact Model.semantics_reduct f.sig M (elgotSemantics M.target.sig M.target.rules handler)

end Silmaril.Calculi.Forth.Institution.Specification
