module

public import Silmaril.Prelude.LocatedLayout.Iso.Defs
public import Silmaril.Prelude.LocatedLayout.Alignment.Thms

/-! # Comparing admissible bases along an isomorphism -/

public section
namespace Silmaril.LocatedLayout.LayoutOnlyIso

variable {T U : Type*} {g : T → Layout} {h : U → Layout} (i : LayoutOnlyIso g h)

theorem stronger_iff :
    i.stronger ↔ ∀ x base, (g x).align ∣ base → (h (i.equiv x)).align ∣ base :=
  forall_congr' fun x => LocatedLayout.stronger_iff _ _ (i.size_eq x)

theorem weaker_iff :
    i.weaker ↔ ∀ x base, (h (i.equiv x)).align ∣ base → (g x).align ∣ base :=
  forall_congr' fun x => LocatedLayout.weaker_iff _ _ (i.size_eq x)

theorem stronger_and_weaker_iff :
    i.stronger ∧ i.weaker ↔ ∀ x, g x = h (i.equiv x) := by
  simp only [stronger, weaker, ← forall_and, LocatedLayout.stronger_and_weaker_iff]

end Silmaril.LocatedLayout.LayoutOnlyIso
