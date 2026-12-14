module

public import Silmaril.Prelude.Header.Category.Defs
public import Mathlib.CategoryTheory.Category.Cat

/-! # Strict isomorphisms for intersecting predicates

Repackage the same bundle and function. The two composites are identities by
structure eta and proof irrelevance, including for a differently spelled intersection.
-/

@[expose] public section

namespace Silmaril.Header

open CategoryTheory

universe u v

namespace Restriction

variable {C : Type u} [Category.{v} C] (A B S : ObjectProperty C)

def inside : ObjectProperty A.FullSubcategory := fun X => B X.obj

/-- Flatten or nest the proofs, never the underlying data. -/
def iso (h : ∀ X, S X ↔ A X ∧ B X) :
    Cat.of S.FullSubcategory ≅ Cat.of (inside A B).FullSubcategory where
  hom := ((inside A B).lift (ObjectProperty.ιOfLE (fun X hx => ((h X).1 hx).1))
    (fun X => ((h X.obj).1 X.property).2)).toCatHom
  inv := (S.lift ((inside A B).ι ⋙ A.ι)
    (fun X => (h X.obj.obj).2 ⟨X.obj.property, X.property⟩)).toCatHom
  hom_inv_id := rfl
  inv_hom_id := rfl

end Restriction

variable (R : Type u) [Blob.Image R] [Blob.Canon R] [Faithful R]

namespace SpecificObj

abbrev satisfies (P Q : R → Prop) : ObjectProperty (SpecificObj R P) :=
  Restriction.inside (SpecificBundle.within P) (SpecificBundle.within Q)

/-- Identify a named predicate with the full subcategory cut out by Q inside P. -/
def restrictionIso (P Q S : R → Prop) (h : ∀ r, S r ↔ P r ∧ Q r) :
    Cat.of (SpecificObj R S) ≅ Cat.of (satisfies R P Q).FullSubcategory :=
  Restriction.iso (SpecificBundle.within P) (SpecificBundle.within Q) (SpecificBundle.within S) fun _ =>
    ⟨fun ok => ⟨fun x => ((h _).1 (ok x)).1, fun x => ((h _).1 (ok x)).2⟩,
     fun ok x => (h _).2 ⟨ok.1 x, ok.2 x⟩⟩

abbrev intersectionIso (P Q : R → Prop) :=
  restrictionIso R P Q (fun r => P r ∧ Q r) (fun _ => Iff.rfl)

def intersectionEquivalence (P Q : R → Prop) :
    SpecificObj R (fun r => P r ∧ Q r) ≌ (satisfies R P Q).FullSubcategory :=
  Cat.equivOfIso (intersectionIso R P Q)

variable {R} {P Q S : R → Prop}

theorem inclusion_id : inclusion (fun r (e : P r) => e) = 𝟭 (SpecificObj R P) := rfl

theorem inclusion_comp (h : ∀ r, P r → Q r) (k : ∀ r, Q r → S r) :
    inclusion h ⋙ inclusion k = inclusion (fun r e => k r (h r e)) := rfl

theorem inclusion_forget (h : ∀ r, P r → Q r) :
    inclusion h ⋙ forget = forget := rfl

theorem restrictionIso_inclusion (h : ∀ r, S r ↔ P r ∧ Q r) :
    (restrictionIso R P Q S h).hom.toFunctor ⋙ (satisfies R P Q).ι =
      inclusion (fun r e => ((h r).1 e).1) := rfl

end SpecificObj


namespace ImagesObj

abbrev satisfies (m : Mode) (P Q : R → Prop) : ObjectProperty (ImagesObj R m P) :=
  Restriction.inside (ImagesBundle.within (m := m) P) (ImagesBundle.within Q)

/-- Identify a named predicate with the full subcategory cut out by Q inside P. -/
def restrictionIso (m : Mode) (P Q S : R → Prop) (h : ∀ r, S r ↔ P r ∧ Q r) :
    Cat.of (ImagesObj R m S) ≅ Cat.of (satisfies R m P Q).FullSubcategory :=
  Restriction.iso (ImagesBundle.within (m := m) P) (ImagesBundle.within Q) (ImagesBundle.within S) fun _ =>
    ⟨fun ok => ⟨fun x r hr => ((h _).1 (ok x r hr)).1, fun x r hr => ((h _).1 (ok x r hr)).2⟩,
     fun ok x r hr => (h _).2 ⟨ok.1 x r hr, ok.2 x r hr⟩⟩

abbrev intersectionIso (m : Mode) (P Q : R → Prop) :=
  restrictionIso R m P Q (fun r => P r ∧ Q r) (fun _ => Iff.rfl)

def intersectionEquivalence (m : Mode) (P Q : R → Prop) :
    ImagesObj R m (fun r => P r ∧ Q r) ≌ (satisfies R m P Q).FullSubcategory :=
  Cat.equivOfIso (intersectionIso R m P Q)

variable {R} {m : Mode} {P Q S : R → Prop}

theorem inclusion_id : inclusion (m := m) (fun r (e : P r) => e) = 𝟭 (ImagesObj R m P) := rfl

theorem inclusion_comp (h : ∀ r, P r → Q r) (k : ∀ r, Q r → S r) :
    inclusion (m := m) h ⋙ inclusion k = inclusion (fun r e => k r (h r e)) := rfl

theorem inclusion_forget (h : ∀ r, P r → Q r) :
    inclusion (m := m) h ⋙ forget = forget := rfl

theorem restrictionIso_inclusion (h : ∀ r, S r ↔ P r ∧ Q r) :
    (restrictionIso R m P Q S h).hom.toFunctor ⋙ (satisfies R m P Q).ι =
      inclusion (fun r e => ((h r).1 e).1) := rfl

end ImagesObj

end Silmaril.Header
