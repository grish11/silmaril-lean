module

public import Silmaril.SSA.NominalResumptions.Covers

@[expose] public section

namespace Silmaril.SSA.NominalResumptions

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits

namespace Proofs

open Endofunctor
variable {A I : Type} {F : NomSet A ⥤ NomSet A} (G : I → NomSet A)

-- The index set of all countable chains remains in Type, even though
-- the nominal category and its coalgebra category live in Type 1.
private structure Chain (F : NomSet A ⥤ NomSet A) where
  idx : ℕ → I
  next (n : ℕ) : G (idx n) ⟶ F.obj (G (idx (n+1)))

attribute [local instance] HeapAccessible.hasColimits

private noncomputable def model (t : Chain G F) : Coalgebra F where
  V := ∐ (G ∘ t.idx)
  str := Sigma.desc (fun n => t.next n ≫ F.map (Sigma.ι (G ∘ t.idx) (n+1)))

private theorem realizes (t : Chain G F) (C : Coalgebra F) (m : ∀ n, G (t.idx n) ⟶ C.V)
    (hm : ∀ n, t.next n ≫ F.map (m (n+1)) = m n ≫ C.str) :
    ∃ f : model G t ⟶ C, ∀ n, Sigma.ι (G ∘ t.idx) n ≫ f.f = m n := by
  let d := Sigma.desc m
  have hd : (model G t).str ≫ F.map d = d ≫ C.str := by
    apply Sigma.hom_ext
    intro n
    simp only [model, d, Sigma.ι_comp_desc_assoc, Category.assoc, ← Functor.map_comp, Sigma.ι_comp_desc]
    exact hm n
  exact ⟨⟨d, hd⟩, fun n => Sigma.ι_comp_desc m n⟩

private theorem cover_by_chains
    (points : ∀ (X : NomSet A) (x : X), ∃ (i : I) (f : G i ⟶ X) (y : G i), f y = x)
    (lift : ∀ (i : I) (X : NomSet A) (f : G i ⟶ F.obj X),
      ∃ (j : I) (g : G j ⟶ X) (h : G i ⟶ F.obj (G j)), h ≫ F.map g = f) :
    Nonempty (CoalgebraCover F) := by
  refine ⟨⟨Chain G F, model G, ?_⟩⟩
  intro C x
  obtain ⟨i, f, y, hy⟩ := points C.V x
  let L := Σ j, G j ⟶ C.V
  choose j g h hh using fun z : L => lift z.1 C.V (z.2 ≫ C.str)
  let z : ℕ → L := Nat.rec ⟨i, f⟩ fun _ w => ⟨j w, g w⟩
  let t : Chain G F := ⟨fun n => (z n).1, fun n => h (z n)⟩
  obtain ⟨k, hk⟩ := realizes G t C (fun n => (z n).2) (fun n => hh (z n))
  exact ⟨t, k, Sigma.ι (G ∘ t.idx) 0 y, (HeapSlice.congr_apply (hk 0) y).trans hy⟩

variable {κ : Cardinal.{0}} [Fact κ.IsRegular]

private theorem factors (hG : (ObjectProperty.ofObj G).IsCardinalFilteredGenerator κ)
    (T : NomSet A ⥤ NomSet A) [T.IsCardinalAccessible κ]
    {U X : NomSet A} [IsCardinalPresentable U κ] (f : U ⟶ T.obj X) :
    ∃ (j : I) (g : G j ⟶ X) (h : U ⟶ T.obj (G j)), h ≫ T.map g = f := by
  obtain ⟨J, _, _, ⟨p⟩⟩ := hG.exists_colimitsOfShape X
  have := Functor.preservesColimitsOfShape_of_isCardinalAccessible T κ J
  obtain ⟨i, h, e⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ
    (isColimitOfPreserves T p.isColimit) f
  obtain ⟨j, eq⟩ := (ObjectProperty.ofObj_iff G _).1 (p.prop_diag_obj i)
  refine ⟨j, ?_⟩
  rw [eq]
  exact ⟨p.ι.app i, h, e⟩

open HeapAccessible
attribute [local instance] Cardinal.fact_isRegular_aleph0

theorem exists_cover [DecidableEq A] [Infinite A] (T : NomSet A ⥤ NomSet A)
    [T.IsCardinalAccessible κ] : Nonempty (CoalgebraCover T) := by
  have := NominalResumptions.locallyFinitelyPresentable A
  have hle : Cardinal.aleph0 ≤ κ := Cardinal.IsRegular.aleph0_le Fact.out
  have := IsCardinalLocallyPresentable.of_le (NomSet A) hle
  obtain ⟨P, _, hP⟩ := HasCardinalFilteredGenerator.exists_small_generator (NomSet A) κ
  obtain ⟨I, G, rfl⟩ := ObjectProperty.Small.exists_eq_ofObj.{0} P
  apply cover_by_chains G
  · intro X x
    have := probe_presentable (shapeOf x)
    have := isCardinalPresentable_of_le (probe (shapeOf x)) hle
    obtain ⟨j, g, h, e⟩ := factors G hP (𝟭 _) (nameElement x)
    exact ⟨j, g, h (origin (shapeOf x)), (HeapSlice.congr_apply e _).trans (nameElement_origin x)⟩
  · intro i X f
    have : IsCardinalPresentable (G i) κ := hP.le_isCardinalPresentable _ ⟨i⟩
    exact factors G hP T f

end Proofs
end Silmaril.SSA.NominalResumptions
