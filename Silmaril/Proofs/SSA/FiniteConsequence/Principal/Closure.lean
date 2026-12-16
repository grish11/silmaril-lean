module

public import Silmaril.SSA.FiniteConsequence.Principal.Defs

/-! # Closure of principal ideals under the indexed operations -/

public section

namespace Silmaril.Proofs.SSA.FiniteConsequence.Principal

open Silmaril.SSA.FiniteConsequence Principal

universe u
variable {D A B C : Type u}

private theorem single {f : Arrow D A} {X : Set D} (h : f.small X) {d : D} (hd : d ∈ X) :
    f.small {d} := f.subset (Set.singleton_subset_iff.mpr hd) h

private theorem principal {f : Arrow D A} (h : ∀ X, (∀ d ∈ X, f.small {d}) → f.small X) :
    f.Principal := ⟨{d | f.small {d}}, fun X => ⟨fun s _ hd => single s hd, h X⟩⟩

theorem reidx (v : C → D) (f : Hom D A) : (Arrow.reidx v f.val).Principal := by
  obtain ⟨U, h⟩ := f.property
  exact ⟨v ⁻¹' U, fun X => (h (v '' X)).trans Set.image_subset_iff⟩

theorem bind (f : Hom D A) (g : Hom (D × A) B) : (f.val.bind g.val).Principal := by
  apply principal
  intro X h
  refine ⟨(small_iff f X).mpr fun d hd => (h d hd).1, (small_iff g _).mpr ?_⟩
  rintro ⟨d, a⟩ ⟨hd, ha⟩
  exact single (h d hd).2 ⟨rfl, ha⟩

theorem case (f : Hom (D × A) C) (g : Hom (D × B) C) : (f.val.case g.val).Principal := by
  apply principal
  intro X h
  exact ⟨(small_iff f _).mpr fun d hd => single (h (Arrow.left d) hd).1 rfl,
    (small_iff g _).mpr fun d hd => single (h (Arrow.right d) hd).2 rfl⟩

private theorem origin {r : D × A → Set (B ⊕ A)} {X : Set (D × A)} {d : D} {a : A}
    (h : Arrow.Visits r X d a) :
    ∃ t ∈ X, Arrow.Visits r {t} d a := by
  induction h with
  | start s => exact ⟨_, s, .start rfl⟩
  | more _ e ih =>
    obtain ⟨t, s, v⟩ := ih
    exact ⟨t, s, v.more e⟩

theorem iter (f : Hom (D × A) (B ⊕ A)) : f.val.iter.Principal := by
  apply principal
  intro X h
  apply (small_iff f _).mpr
  rintro ⟨d, a⟩ v
  obtain ⟨t, s, e⟩ := origin v
  exact single (f := f.val) (X := Arrow.reachable f.val.ret {t}) (d := (d,a)) (h t s) e

end Silmaril.Proofs.SSA.FiniteConsequence.Principal
