module

public import Silmaril.Semantics.Pomset.Thms

/-! # Substitution of labelled pomsets -/

@[expose] public section

namespace Silmaril.Semantics.Pomset

universe u v w
variable {A : Type v} {B : Type w}

/-- Replace each occurrence with its own copy of the pomset assigned to its label.
This is the lexicographic sum already implemented by `flatten`. -/
def bind (P : Pomset.{u} A) (f : A → Pomset.{u} B) : Pomset.{u} B :=
  (P.relabel f).flatten

theorem bind_lt (P : Pomset.{u} A) (f : A → Pomset.{u} B)
    (e d : P.E) (x : (f (P.label e)).E) (y : (f (P.label d)).E) :
    (P.bind f).lt ⟨e, x⟩ ⟨d, y⟩ ↔
      P.lt e d ∨ ∃ h : e = d, (f (P.label d)).lt (h ▸ x) y :=
  Iff.rfl

@[simp] theorem bind_label (P : Pomset.{u} A) (f : A → Pomset.{u} B)
    (e : P.E) (x : (f (P.label e)).E) :
    (P.bind f).label ⟨e, x⟩ = (f (P.label e)).label x := rfl

/-- The fibre of an occurrence disappears exactly when its replacement is empty. -/
theorem exists_bind_event_iff (P : Pomset.{u} A) (f : A → Pomset.{u} B) (e : P.E) :
    (∃ p : (P.bind f).E, p.1 = e) ↔ Nonempty (f (P.label e)).E :=
  ⟨fun ⟨p, h⟩ => h ▸ ⟨p.2⟩, fun ⟨x⟩ => ⟨⟨e, x⟩, rfl⟩⟩

/-- Output labels are exactly those occurring in replacements of occurring input labels. -/
theorem exists_bind_label_iff (P : Pomset.{u} A) (f : A → Pomset.{u} B) (b : B) :
    (∃ p, (P.bind f).label p = b) ↔ ∃ e x, (f (P.label e)).label x = b :=
  ⟨fun ⟨p, h⟩ => ⟨p.1, p.2, h⟩, fun ⟨e, x, h⟩ => ⟨⟨e, x⟩, h⟩⟩

end Silmaril.Semantics.Pomset
