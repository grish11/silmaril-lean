module

public import Silmaril.Calculi.Forth.Institution.Specification.Order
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

-- Index by the observation even when a concrete dialect reduces the alphabet projection.
instance finite_congruence (P : Specification finite) :
    Congruence (C := Programs (no_index P.sig)) P.equations :=
  P.congruence (fun M _ => M.finite_eq_append)

instance open_congruence (P : Specification openTraces) :
    Congruence (C := Programs (no_index P.sig)) P.equations :=
  P.congruence (fun M _ => M.open_eq_append)

theorem finite_comp (P : Specification finite) {a b c d : P.Arrow} :
    P.Refines a b → P.Refines c d → P.Refines (a ≫ c) (b ≫ d) :=
  P.refines_comp (fun M _ => M.finite_le_append)

theorem open_comp (P : Specification openTraces) {a b c d : P.Arrow} :
    P.Refines a b → P.Refines c d → P.Refines (a ≫ c) (b ≫ d) :=
  P.refines_comp (fun M _ => M.open_le_append)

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

/-- The interpretations of the dialect jointly reflect the order. -/
theorem relations_refines_iff (P : Specification finite) (a b : P.Arrow) :
    P.Refines a b ↔ ∀ (M : Model P.sig System.sig) (h : P.Accepts M),
      ((P.relations M h).map a).rel ⊆ ((P.relations M h).map b).rel := by
  obtain ⟨p, rfl⟩ := P.ofCode_surjective a
  obtain ⟨q, rfl⟩ := P.ofCode_surjective b
  exact (P.refines_ofCode_iff p q).trans ⟨fun h M k => (M.finite_le_iff p q).mp (h ⟨M⟩ k),
    fun h M k => (M.as.finite_le_iff p q).mpr (h M.as k)⟩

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

/-- For open specifications use the trace order on unhandled requests. -/
theorem trees_refines_iff (P : Specification openTraces) (a b : P.Arrow) :
    P.Refines a b ↔ ∀ (M : Model P.sig System.sig) (h : P.Accepts M) (x : M.target.Reply),
      ITree.TraceLE ((P.interpret M h Denotation.request).map a x)
        ((P.interpret M h Denotation.request).map b x) := by
  obtain ⟨p, rfl⟩ := P.ofCode_surjective a
  obtain ⟨q, rfl⟩ := P.ofCode_surjective b
  exact (P.refines_ofCode_iff p q).trans ⟨fun h M k => (M.open_le_iff p q).mp (h ⟨M⟩ k),
    fun h M k => (M.as.open_le_iff p q).mpr (h M.as k)⟩

end Silmaril.Calculi.Forth.Institution.Specification
