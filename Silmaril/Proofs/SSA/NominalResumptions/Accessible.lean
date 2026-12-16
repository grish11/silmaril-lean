module

public import Silmaril.SSA.NominalResumptions.Defs

@[expose] public section

namespace Silmaril.SSA.NominalResumptions

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits

namespace Proofs

open HeapAccessible
variable {A J : Type} [SmallCategory J] {κ : Cardinal.{0}} [Fact κ.IsRegular]
  [IsCardinalFiltered J κ] (D : J ⥤ NomSet A)

private theorem simultaneous {B : Type} {i : J} (hb : HasCardinalLT B κ)
    (x y : B → D.obj i) (h : ∀ b, put D i (x b) = put D i (y b)) :
    ∃ (j : J) (u : i ⟶ j), ∀ b, D.map u (x b) = D.map u (y b) := by
  have := isFiltered_of_isCardinalFiltered J κ
  choose j u hu using fun b => (put_eq D _ _).1 (h b)
  obtain ⟨k, v, w, hw⟩ := IsCardinalFiltered.wideSpan u hb
  refine ⟨k, w, fun b => ?_⟩
  rw [← hw b, D.map_comp]
  exact congrArg (D.map (v b)).toFun (hu b)

private theorem lift_small (ha : HasCardinalLT (FinPerm A) κ) {U : NomSet A}
    (hu : HasCardinalLT U.carrier κ) (f : U ⟶ apex D) :
    ∃ (j : J) (g : U ⟶ D.obj j), g ≫ leg D j = f := by
  choose i x hx using fun a : U => exists_put D (f a)
  let k := IsCardinalFiltered.max i hu
  let z : U → D.obj k := fun a => D.map (IsCardinalFiltered.toMax i hu a) (x a)
  have hz (a : U) : leg D k (z a) = f a := (put_map D _ _).trans (hx a)
  have he (b : FinPerm A × U.carrier) :
      leg D k (z (b.1 • b.2)) = leg D k (b.1 • z b.2) := by
    rw [Hom.map_smul, hz, hz, Hom.map_smul]
  obtain ⟨j, u, he'⟩ := simultaneous D (hasCardinalLT_prod (Cardinal.IsRegular.aleph0_le Fact.out) ha hu)
    (fun b => z (b.1 • b.2)) (fun b => b.1 • z b.2) he
  refine ⟨j, ⟨fun a => D.map u (z a), ?_, fun _ => Subsingleton.elim _ _⟩, ?_⟩
  · exact fun π a => (he' (π, a)).trans (Hom.map_smul _ _ _)
  · exact Hom.ext fun a => (put_map D u _).trans (hz a)

/-- All the collisions of a small family in the colimit already occur at one stage. -/
private theorem factor_leg {U : NomSet A} (hu : HasCardinalLT U.carrier κ)
    {i : J} (f : U ⟶ D.obj i) :
    ∃ (j : J) (u : i ⟶ j) (V : NomSet A) (p : U ⟶ V) (m : V ⟶ apex D) (g : V ⟶ D.obj j),
      Function.Injective m ∧ p ≫ m = f ≫ leg D i ∧ p ≫ g = f ≫ D.map u := by
  let q := f ≫ leg D i
  let B := {b : U.carrier × U.carrier // q b.1 = q b.2}
  have hB : HasCardinalLT B κ :=
    (hasCardinalLT_prod (Cardinal.IsRegular.aleph0_le Fact.out) hu hu).of_injective _ Subtype.val_injective
  obtain ⟨j, u, h⟩ := simultaneous D hB (fun b => f b.1.1) (fun b => f b.1.2) (fun b => b.2)
  let V := Predicate.range q
  let p := V.factor q fun x => ⟨x, rfl⟩
  have hp : Function.Surjective p := fun y => by
    obtain ⟨x, hx⟩ := y.property
    exact ⟨x, Subtype.ext hx⟩
  choose l hl using hp
  let g := fun y => D.map u (f (l y))
  have hg (a : U) : g (p a) = D.map u (f a) :=
    h ⟨(l (p a), a), congrArg Subtype.val (hl (p a))⟩
  refine ⟨j, u, V.sub, p, V.incl, ⟨g, ?_, fun _ => Subsingleton.elim _ _⟩,
    Subtype.val_injective, rfl, Hom.ext hg⟩
  intro π y
  rw [← hl y, ← Hom.map_smul, hg, hg, Hom.map_smul, Hom.map_smul]

theorem accessibleAt (F : NomSet A ⥤ NomSet A) (ha : HasCardinalLT (FinPerm A) κ)
    (inputs : SmallInputs F κ) (inj : KeepsInjections F) : F.IsCardinalAccessible κ := by
  refine ⟨fun J _ _ => ?_⟩
  have := isFiltered_of_isCardinalFiltered J κ
  refine ⟨fun {D} => preservesColimit_of_preserves_colimit_cocone (sliceColimit D)
    (filteredColimit (D ⋙ F) (F.mapCocone (sliceCocone D)) ?_ ?_)⟩
  · intro z
    obtain ⟨U, hu, f, ⟨x, hx⟩, _⟩ := inputs (apex D) z z
    obtain ⟨j, g, hg⟩ := lift_small D ha hu f
    refine ⟨j, F.map g x, ?_⟩
    rw [← hg, F.map_comp] at hx
    exact hx
  · intro i x y eq
    obtain ⟨U, hu, f, ⟨a, rfl⟩, ⟨b, rfl⟩⟩ := inputs (D.obj i) x y
    obtain ⟨j, u, V, p, m, g, hm, em, eg⟩ := factor_leg D hu f
    have H : F.map p a = F.map p b := by
      apply inj m hm
      change (F.map p ≫ F.map m) a = (F.map p ≫ F.map m) b
      rw [← F.map_comp, em, F.map_comp]
      exact eq
    refine ⟨j, u, ?_⟩
    change (F.map f ≫ F.map (D.map u)) a = (F.map f ≫ F.map (D.map u)) b
    rw [← F.map_comp, ← eg, F.map_comp]
    exact congrArg (F.map g).toFun H

theorem smallInputs_of_uses (F : NomSet A ⥤ NomSet A) (ha : HasCardinalLT (FinPerm A) κ)
    (h : ∀ X (x : F.obj X), ∃ (I : Type) (f : I → X), HasCardinalLT I κ ∧ Uses F x f) :
    SmallInputs F κ := fun X x y =>
  let ⟨I, f, hi, hf⟩ := h X x
  let ⟨J, g, hj, hg⟩ := h X y
  let P := hull (Sum.elim f g)
  ⟨P.sub, hull_small ha ((hasCardinalLT_sum_iff I J κ (Cardinal.IsRegular.aleph0_le Fact.out)).2
    ⟨hi, hj⟩) _, P.incl, hf P fun i => ⟨1, .inl i, one_smul _ _⟩,
    hg P fun j => ⟨1, .inr j, one_smul _ _⟩⟩

end Proofs
end Silmaril.SSA.NominalResumptions
