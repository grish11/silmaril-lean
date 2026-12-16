module

public import Silmaril.SSA.NominalResumptions.Early

@[expose] public section

namespace Silmaril.SSA.NominalResumptions

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits

open scoped Pointwise
variable {A : Type} [DecidableEq A] [Infinite A] (D : Frames A) {X : NomSet A}

/-- For the literal equivariant reading there is no additional
restriction from testing all renamings. -/
theorem Frames.fixed_iff (h : D.fixed = true) (s : D.Data X) :
    D.Legal s ↔ (∀ π : FinPerm A, π • s = s) ∧ D.Laws s :=
  ⟨fun a => ⟨a.fixed h, by simpa only [one_smul] using a.laws 1⟩,
    fun ⟨hf, hl⟩ => ⟨⟨∅, fun π _ => hf π⟩, fun _ => hf, fun π => by rw [hf]; exact hl⟩⟩

theorem Frames.atom_constant (h : D.fixed = true)
    (f : nominalSet A A ⟶ D.functor.obj X) (a b : A) : f a = f b := by
  have e := (Hom.map_smul f (FinPerm.swap a b) a).trans (Subtype.ext ((f a).property.fixed h _))
  exact (congrArg f.toFun (FinPerm.swap_apply_left a b)).symm.trans e |>.symm

/-- Literal equivariance of each family is too strong to carry a
return that distinguishes free names. -/
theorem Frames.no_injective_atom_return (h : D.fixed = true)
    (f : nominalSet A A ⟶ D.functor.obj (nominalSet A A)) : ¬ Function.Injective f := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  exact fun inj => hab (inj (D.atom_constant h f a b))

/-- Returning a name with no private names really would distinguish it. -/
theorem emptyRestriction_injective {B : Type} [Nominal A B] :
    Function.Injective (Res.mk (∅ : Finset A) : B → Res A B) := by
  intro x y h
  obtain ⟨π, he, hf⟩ := Res.mk_eq_mk.mp h
  exact (smul_eq_of_fixes_supp (fun a ha => (hf a ha).1 (by simp))).symm.trans he

end Silmaril.SSA.NominalResumptions
