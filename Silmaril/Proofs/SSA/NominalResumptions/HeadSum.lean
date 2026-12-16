module

public import Silmaril.SSA.NominalResumptions.HeadSum

@[expose] public section

namespace Silmaril.SSA.NominalResumptions

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits

namespace Proofs

open ResumptionModel
variable {A : Type} [DecidableEq A] (Fml X Y : NomSet A)

omit [DecidableEq A] in
private theorem widen_inj : Function.Injective (widen Fml X Y) := by
  rintro (a | ⟨k, a, r⟩) (b | ⟨l, b, s⟩) eq
  · exact a.elim
  · exact a.elim
  · exact b.elim
  · obtain ⟨rfl, e, h⟩ := RawHead.op.inj eq
    rw [eq_of_heq e, eq_of_heq h]

theorem joinHeads_bijective : Function.Bijective (joinHeads Fml X Y) := by
  constructor
  · rintro (x | z) (x' | z') h
    · exact congrArg Sum.inl (RawHead.ret.inj (congrArg Subtype.val h))
    · rcases z' with ⟨(e | ⟨k, a, r⟩), _⟩
      · exact e.elim
      · cases congrArg Subtype.val h
    · rcases z with ⟨(e | ⟨k, a, r⟩), _⟩
      · exact e.elim
      · cases congrArg Subtype.val h
    · exact congrArg Sum.inr (Subtype.ext (widen_inj Fml X Y (congrArg Subtype.val h)))
  · rintro ⟨(x | ⟨k, a, r⟩), s, hs⟩
    · exact ⟨.inl x, rfl⟩
    · have h : Supports (↑s : Set A) (RawHead.op k a r : RawHead A Fml (empty A) Y) :=
        pull_support (widen_inj Fml X Y) (widen_eqv Fml X Y) hs
      exact ⟨.inr ⟨.op k a r, s, h⟩, rfl⟩

theorem joinHeads_natural {Z : NomSet A} (f : Y ⟶ Z) :
    (sums A).map (𝟙 X) ((nodes Fml).map f) ≫ joinHeads Fml X Z =
      joinHeads Fml X Y ≫ (heads Fml X).map f := by
  apply Hom.ext
  rintro (x | ⟨(e | ⟨k, a, r⟩), h⟩)
  · rfl
  · exact e.elim
  · rfl

end Proofs
end Silmaril.SSA.NominalResumptions
