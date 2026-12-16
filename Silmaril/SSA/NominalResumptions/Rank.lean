module

public import Silmaril.SSA.NominalResumptions.Segments
import Silmaril.Proofs.SSA.NominalResumptions.Rank

@[expose] public section

namespace Silmaril.SSA.NominalResumptions

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits

namespace Frames

variable {A : Type} [DecidableEq A] [Infinite A] (D : Frames A)
  {κ : Cardinal.{0}} [Fact κ.IsRegular]

/-- No bound on the result type, number of metadata values or number
of frame words is needed in addition to the bound on *tagged* exits. -/
theorem accessibleAt (ha : HasCardinalLT (FinPerm A) κ)
    (hp : HasCardinalLT D.Part.carrier κ) (hk : HasCardinalLT D.K κ) :
    D.functor.IsCardinalAccessible κ :=
  NominalResumptions.accessibleAt _ ha (Proofs.frames_small D ha hp hk) D.keepsInjections

theorem layer_accessibleAt (Fml X : NomSet A) (ha : HasCardinalLT (FinPerm A) κ)
    (hp : HasCardinalLT D.Part.carrier κ) (hk : HasCardinalLT D.K κ)
    (hr : HasCardinalLT (Responses A) κ) : (D.layer Fml X).IsCardinalAccessible κ := by
  have := heads_accessibleAt Fml X ha hr
  have := D.accessibleAt ha hp hk
  infer_instance

/-- One rank works for all result and annotation types. -/
abbrev RankInputs := FinPerm A ⊕ D.Part.carrier ⊕ D.K ⊕ Responses A

theorem rank_suffices (h : HasCardinalLT D.RankInputs κ) :
    D.functor.IsCardinalAccessible κ ∧ ∀ Fml X, (D.layer Fml X).IsCardinalAccessible κ := by
  simp only [RankInputs, hasCardinalLT_sum_iff _ _ κ (Cardinal.IsRegular.aleph0_le Fact.out)] at h
  obtain ⟨a, p, k, r⟩ := h
  exact ⟨D.accessibleAt a p k, fun Fml X => D.layer_accessibleAt Fml X a p k r⟩

theorem accessible : D.functor.IsAccessible.{0} ∧ ∀ Fml X, (D.layer Fml X).IsAccessible.{0} := by
  obtain ⟨κ, hκ, h⟩ := HasCardinalLT.exists_regular_cardinal.{0} D.RankInputs
  have := Fact.mk hκ
  exact ⟨⟨κ, inferInstance, (D.rank_suffices h).1⟩,
    fun F X => ⟨κ, inferInstance, (D.rank_suffices h).2 F X⟩⟩

end Frames

end Silmaril.SSA.NominalResumptions
