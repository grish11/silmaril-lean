module

public import Silmaril.SSA.NominalResumptions.Tests

@[expose] public section

namespace Silmaril.SSA.NominalResumptions

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits

namespace Proofs

open ResumptionModel Frames
open scoped Pointwise
variable {A : Type} [DecidableEq A] [Infinite A]
  (D : Frames A) {X Y Z : NomSet A}

theorem read_injective : Function.Injective (D.read (X := X)) := by
  intro s t h
  apply Subtype.ext
  apply Prod.ext
  · have ht : (D.read t (.inr s.val.1)).inf := by rw [← h]; rfl
    exact Sum.inr.inj ht
  · ext ⟨i, o⟩
    have key (v : D.Segment X) : (i, o) ∈ v.val.2 ↔ (1, o) ∈ (D.read v (.inl i)).ex :=
      ⟨fun a => ⟨i, rfl, rfl, a⟩, fun ⟨j, e, _, b⟩ => (Sum.inl.inj e).symm ▸ b⟩
    rw [key, key, h]

theorem read_natural (f : X ⟶ Y) (s : D.Segment X) (t : D.profile.I) :
    D.read (D.functor.map f s) t = mapObs (arrow f) (D.read s t) := by
  apply congrArg (fun e => Seg.Obs.mk e (∅ : Set (Res A Unit)) (t = Sum.inr s.val.1))
  ext ⟨m, y⟩
  constructor
  · rintro ⟨i, e, hm, ⟨⟨j, x⟩, hx, he⟩⟩
    cases he
    exact ⟨x, ⟨_, e, hm, hx⟩, rfl⟩
  · rintro ⟨x, ⟨i, e, hm, h⟩, rfl⟩
    exact ⟨i, e, hm, (i, x), h, rfl⟩

theorem read_bound (s : D.Segment X) (t : D.profile.I) : Bounded D.K (D.read s t).ex := by
  cases t with
  | inr m =>
    exact ⟨fun _ => none, fun _ ⟨_, e, _⟩ => by cases e⟩
  | inl i =>
    have h := s.property.laws 1
    rw [one_smul] at h
    obtain ⟨g, hg⟩ := h.bounded (D.input i)
    refine ⟨fun k => (g k).map (fun v => (1, v.2)), ?_⟩
    rintro ⟨m, x⟩ ⟨j, e, hm, hx⟩
    cases Sum.inl.inj e
    obtain ⟨k, hk⟩ := hg (i, x) ⟨hx, rfl⟩
    exact ⟨k, by dsimp only; rw [hk]; exact congrArg (fun z => some (z, x)) hm.symm⟩

end Proofs
end Silmaril.SSA.NominalResumptions
