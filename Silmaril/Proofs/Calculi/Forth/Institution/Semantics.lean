module

public import Silmaril.Calculi.Forth.Institution.Semantics.Factorization

public section
namespace Silmaril.Calculi.Forth.Institution.Proofs

open CategoryTheory Effects

variable {X : Alphabet} (M : Model X System.sig) (p q : List X.Word)

theorem finite_le_iff :
    M.Sat finite (.le p q) ↔ (M.finiteFunctor.map (arrow p)).rel ⊆
      (M.finiteFunctor.map (arrow q)).rel := by
  constructor
  · rintro h ⟨r, o⟩ hp
    cases r with
    | ok s => exact (M.finite_iff_rel q s o).mp (h ((M.finite_iff_rel p s o).mpr hp))
    | error e s => exact (M.finite_error q e s o).mpr ((M.finite_error p e s o).mp hp)
  · rintro h ⟨s, o⟩ hp
    exact (M.finite_iff_rel q s o).mpr (h ((M.finite_iff_rel p s o).mp hp))

theorem finite_eq_iff :
    M.Sat finite (.eq p q) ↔ M.finiteFunctor.map (arrow p) = M.finiteFunctor.map (arrow q) := by
  constructor
  · intro h
    apply RelCat.Hom.ext
    exact Set.Subset.antisymm ((finite_le_iff M p q).mp h.subset) ((finite_le_iff M q p).mp h.superset)
  · intro h
    exact Set.Subset.antisymm ((finite_le_iff M p q).mpr (by rw [h]))
      ((finite_le_iff M q p).mpr (by rw [h]))

theorem finite_append (s : M.target.Store) (o : M.target.Reply) :
    (s, o) ∈ M.behavior finite (p ++ q) ↔
      (∃ t, (s, .ok t) ∈ M.behavior finite p ∧ (t, o) ∈ M.behavior finite q) ∨
      (∃ e t, (s, .error e t) ∈ M.behavior finite p ∧ Reply.error e t = o) := by
  rw [M.finite_iff_rel, map_append]
  constructor
  · rintro ⟨r, hp, hq⟩
    cases r with
    | ok t => exact Or.inl ⟨t, (M.finite_iff_rel _ _ _).mpr hp, (M.finite_iff_rel _ _ _).mpr hq⟩
    | error e t =>
      exact Or.inr ⟨e, t, (M.finite_iff_rel _ _ _).mpr hp, (M.finite_error _ _ _ _).mp hq⟩
  · rintro (⟨t, hp, hq⟩ | ⟨e, t, hp, eq⟩)
    · exact ⟨.ok t, (M.finite_iff_rel _ _ _).mp hp, (M.finite_iff_rel _ _ _).mp hq⟩
    · exact ⟨.error e t, (M.finite_iff_rel _ _ _).mp hp, (M.finite_error _ _ _ _).mpr eq⟩

end Silmaril.Calculi.Forth.Institution.Proofs
