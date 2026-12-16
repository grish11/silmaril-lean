module

public import Silmaril.SSA.NominalResumptions.Segments

@[expose] public section

namespace Silmaril.SSA.NominalResumptions

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits

namespace Proofs

open ResumptionModel Frames
open scoped Pointwise
variable {A : Type} [DecidableEq A] [Infinite A]
  (D : Frames A) {X Y Z : NomSet A}

variable {κ : Cardinal.{0}} [Fact κ.IsRegular]

private theorem events_small (s : D.Segment X)
    (hp : HasCardinalLT D.Part.carrier κ) (hk : HasCardinalLT D.K κ) : HasCardinalLT s.val.2 κ := by
  have h : s.val.2 = ⋃ p, D.exits s.val p := by
    ext e
    simp only [Set.mem_iUnion]
    exact ⟨fun he => ⟨_, he, rfl⟩, fun ⟨_, he, _⟩ => he⟩
  rw [h]
  apply hasCardinalLT_iUnion _ hp
  intro p
  have hl := s.property.laws 1
  rw [one_smul] at hl
  obtain ⟨g⟩ := (bounded_iff _).1 (hl.bounded p)
  exact hk.of_injective g g.injective

/-- Representatives need not be chosen equivariantly. The lifted
family recovers support because the inclusion reflects equality. -/
theorem frames_small (ha : HasCardinalLT (FinPerm A) κ)
    (hp : HasCardinalLT D.Part.carrier κ) (hk : HasCardinalLT D.K κ) :
    SmallInputs D.functor κ := by
  apply smallInputs_of_uses _ ha
  intro X s
  let I := ↥s.val.2
  have rep (i : I) : ∃ (b : Finset A) (x : X) (p : D.Part), Res.mk b (x, p) = i.val.2 := by
    obtain ⟨⟨b, x, p⟩, e⟩ := Quotient.exists_rep i.val.2
    exact ⟨b, x, p, e⟩
  choose b x p hx using rep
  refine ⟨I, x, events_small D s hp hk, fun P h => ?_⟩
  let g : I → D.Event P.sub := fun i => (i.val.1, Res.mk (b i) (⟨x i, h i⟩, p i))
  have hg (i : I) : D.send P.incl (g i) = i.val := Prod.ext rfl (hx i)
  let t : D.Data P.sub := (s.val.1, Set.range g)
  have he : D.push P.incl t = s.val := by
    refine Prod.ext rfl ?_
    ext e
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      rw [hg]; exact i.property
    · intro h
      exact ⟨_, ⟨⟨e, h⟩, rfl⟩, hg ⟨e, h⟩⟩
  exact ⟨⟨t, D.legal_pull P.incl Subtype.val_injective (he.symm ▸ s.property)⟩, Subtype.ext he⟩

end Proofs
end Silmaril.SSA.NominalResumptions
