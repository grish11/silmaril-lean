module

public import Silmaril.Calculi.Forth.Institution.Specification.Defs

/-! # Semantic refinement of quotient arrows -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Institution.Specification

open CategoryTheory

variable {T : Type*} {sig : T → Alphabet} {B : Observation sig} (P : Specification B)

abbrev Arrow := P.project.obj .stack ⟶ P.project.obj .stack

abbrev ofCode (ws : List P.sig.Word) : P.Arrow := P.project.map (arrow ws)

theorem ofCode_surjective : Function.Surjective P.ofCode :=
  (CategoryTheory.Quotient.functor P.equations).map_surjective (X := .stack) (Y := .stack)

theorem ofCode_append (p q : List P.sig.Word) : P.ofCode (p ++ q) = P.ofCode p ≫ P.ofCode q :=
  P.project.map_comp (arrow p) (arrow q)

/-- Require inclusion of observations in every model of the dialect. -/
def Refines (a b : P.Arrow) : Prop :=
  ∃ p q, P.ofCode p = a ∧ P.ofCode q = b ∧ P.Entails (.le p q)

theorem change_refines {Q : Specification B} (f : P ⟶ Q) {a b : P.Arrow} (h : P.Refines a b) :
    Q.Refines ((change f).map a) ((change f).map b) := by
  obtain ⟨p, q, rfl, rfl, hp⟩ := h
  exact ⟨Alphabet.mapCode f.sig p, Alphabet.mapCode f.sig q, rfl, rfl, entails_map f hp⟩

theorem refines_comp (seq : ∀ (M : Model P.sig sig), P.Accepts M →
    ∀ {p p' q q' : List P.sig.Word}, M.Sat B (.le p p') → M.Sat B (.le q q') →
      M.Sat B (.le (p ++ q) (p' ++ q'))) {a b c d : P.Arrow} :
    P.Refines a b → P.Refines c d → P.Refines (a ≫ c) (b ≫ d) := by
  rintro ⟨p, p', rfl, rfl, hp⟩ ⟨q, q', rfl, rfl, hq⟩
  exact ⟨p ++ q, p' ++ q', P.ofCode_append p q, P.ofCode_append p' q',
    fun M m => seq M.as m (hp M m) (hq M m)⟩

variable [Congruence P.equations]

theorem refines_ofCode_iff (p q : List P.sig.Word) :
    P.Refines (P.ofCode p) (P.ofCode q) ↔ P.Entails (.le p q) :=
  ⟨fun ⟨_, _, ep, eq, h⟩ M m =>
    (((P.project_eq_iff _ _).mp ep M m).superset.trans (h M m)).trans
      ((P.project_eq_iff _ _).mp eq M m).subset,
    fun h => ⟨p, q, rfl, rfl, h⟩⟩

theorem refines_trans {a b c : P.Arrow} (h : P.Refines a b) (k : P.Refines b c) : P.Refines a c := by
  obtain ⟨p, q, rfl, rfl, hp⟩ := h
  obtain ⟨r, rfl⟩ := P.ofCode_surjective c
  exact ⟨p, r, rfl, rfl, fun M m => Set.Subset.trans (hp M m) ((P.refines_ofCode_iff _ _).mp k M m)⟩

theorem refines_antisymm {a b : P.Arrow} (h : P.Refines a b) (k : P.Refines b a) : a = b := by
  obtain ⟨p, q, rfl, rfl, hp⟩ := h
  exact (P.project_eq_iff _ _).mpr fun M m =>
    Set.Subset.antisymm (hp M m) ((P.refines_ofCode_iff _ _).mp k M m)

/-- Use explicitly when the semantics of a dialect is fixed. -/
@[instance_reducible] def refinementOrder : PartialOrder P.Arrow where
  le := P.Refines
  le_refl a := by
    obtain ⟨p, rfl⟩ := P.ofCode_surjective a
    exact ⟨p, p, rfl, rfl, fun _ _ => le_rfl⟩
  le_trans _ _ _ := P.refines_trans
  le_antisymm _ _ := P.refines_antisymm

end Silmaril.Calculi.Forth.Institution.Specification
