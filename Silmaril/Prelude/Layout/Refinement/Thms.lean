module

public import Silmaril.Prelude.Layout.Refinement.Defs
public import Mathlib.CategoryTheory.Category.Preorder

/-! # The thin category of layout requirements and change of signature -/

@[expose] public section
namespace Silmaril.Layout

open CategoryTheory

/-- Arrows point from a requirement to a refinement of that requirement. -/
instance : PartialOrder Layout where
  le a b := Refines b a
  le_refl _ := ⟨Nat.le_refl _, Nat.dvd_refl _⟩
  le_trans _ _ _ h g := ⟨h.1.trans g.1, Nat.dvd_trans h.2 g.2⟩
  le_antisymm a b h g := by
    have hs := Nat.le_antisymm h.1 g.1
    have ha := Nat.dvd_antisymm h.2 g.2
    cases a; cases b; simp_all

theorem hom_iff_refines (a b : Layout) : Nonempty (a ⟶ b) ↔ Refines b a :=
  ⟨fun ⟨f⟩ => leOfHom f, fun h => ⟨homOfLE h⟩⟩

/-- Exact characterization by acceptance of storage regions. -/
theorem refines_iff_fits (b a : Layout) :
    Refines b a ↔ ∀ start capacity, Fits b start capacity → Fits a start capacity :=
  ⟨fun h _ _ k => ⟨Nat.dvd_trans h.2 k.1, h.1.trans k.2⟩,
    fun h => (h b.align b.size ⟨Nat.dvd_refl _, Nat.le_refl _⟩).symm⟩

namespace Institution

universe u v w
variable {ι : Type u} {κ : Type v} {τ : Type w}

@[simp] theorem Sentence.map_id (s : Sentence ι) : s.map _root_.id = s := rfl

theorem Sentence.map_comp (f : ι → κ) (g : κ → τ) (s : Sentence ι) :
    s.map (g ∘ f) = (s.map f).map g := rfl

@[simp] theorem reduct_id (m : Model ι) : reduct id m = m := rfl

theorem reduct_comp (f : ι → κ) (g : κ → τ) (m : Model τ) :
    reduct (g ∘ f) m = reduct f (reduct g m) := rfl

/-- Translating the requirement forward and restricting the profile back
give the same answer, including on partial profiles. -/
theorem satisfaction (f : ι → κ) (m : Model κ) (s : Sentence ι) :
    Satisfies m (s.map f) ↔ Satisfies (reduct f m) s := Iff.rfl

theorem satisfies_weaker (m : Model ι) (i : ι) {a b : Layout} (h : a ⟶ b) :
    Satisfies m ⟨i, b⟩ → Satisfies m ⟨i, a⟩ := by
  simp only [Satisfies]; cases m i with
  | error _ => exact id
  | ok _ => exact fun k => le_trans (leOfHom h) k

namespace Table

/-- Different failure reasons can refine each other, so the order is a preorder. -/
instance : Preorder (Table ι) where
  le m n := n.Extends m
  le_refl _ _ _ h := h
  le_trans _ _ _ h k i l e := k i l (h i l e)

theorem hom_iff_extends (m n : Table ι) : Nonempty (m ⟶ n) ↔ n.Extends m :=
  ⟨fun ⟨f⟩ => leOfHom f, fun h => ⟨homOfLE h⟩⟩

theorem reduct_monotone (f : ι → κ) : Monotone (Table.reduct f) :=
  fun _ _ h i l e => h (f i) l e

def reductFunctor (f : ι → κ) : Table κ ⥤ Table ι := (reduct_monotone f).functor

@[simp] theorem reduct_id (m : Table ι) : m.reduct id = m := rfl

theorem reduct_comp (f : ι → κ) (g : κ → τ) (m : Table τ) :
    m.reduct (g ∘ f) = (m.reduct g).reduct f := rfl

theorem satisfies_of_hom {m n : Table ι} (h : m ⟶ n) (s : Sentence ι) :
    Satisfies m.lookup s → Satisfies n.lookup s := by
  unfold Satisfies; cases e : m.lookup s.id with
  | error _ => exact False.elim
  | ok l => rw [leOfHom h s.id l e]; exact id

end Table
end Institution
end Silmaril.Layout
