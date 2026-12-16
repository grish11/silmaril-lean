module

public import Silmaril.SSA.NominalResumptions.Encoding

@[expose] public section

namespace Silmaril.SSA.NominalResumptions

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits

namespace Proofs

open Endofunctor ResumptionModel

variable {A : Type} [DecidableEq A] [Infinite A] {Fml X : NomSet A}
  {T : NomSet A ⥤ NomSet A} (E : Encoding Fml X T)

/-- An orbit of observations must be the image of a *single* element
of the functor. This retains correlations across tests. -/
private def rule : Rule E.tests Fml X where
  holds {Y} _ o := ∃ z : T.obj (nominalSet A Y), ∀ π, E.read (π • z) = o π
  image {Y Z} _ _ f o h := by
    let g : nominalSet A Y ⟶ nominalSet A Z := asHom f
    obtain ⟨z, hz⟩ := h
    exact ⟨T.map g z, fun π => by rw [← Hom.map_smul, E.natural, hz]; rfl⟩

private def system (B : Coalgebra T) : System (rule E) where
  Y := B.V
  next y := E.read (B.str y)
  bound y i := E.bound (B.str y) i
  legal y := ⟨B.str y, fun π => congrArg E.read (Hom.map_smul B.str π y).symm⟩

include E in
theorem hasTerminal : HasTerminal (Coalgebra T) := by
  obtain ⟨B, hB⟩ := exists_final (rule E)
  let V := nominalSet A B.Y
  choose t ht using B.legal
  have h (y : V) : E.read (t y) = B.next y := by simpa only [one_smul] using ht y 1
  let b : V ⟶ T.obj V := ⟨t, fun π y => E.injective ((h (π • y)).trans (ht y π).symm),
    fun _ => Subsingleton.elim _ _⟩
  let C : Coalgebra T := ⟨V, b⟩
  have unique (S : Coalgebra T) : ∃! f : S ⟶ C, True := by
    obtain ⟨f, hf, huniq⟩ := hB (system E S)
    let g : S.V ⟶ V := asHom f
    have hg : S.str ≫ T.map g = g ≫ b := by
      apply Hom.ext
      intro x
      apply E.injective
      exact (E.natural g _).trans ((hf x).symm.trans (h _).symm)
    refine ⟨⟨g, hg⟩, trivial, fun k _ => ?_⟩
    have ek : Commutes (system E S) B (arrow k.f) := by
      intro x
      exact (h _).symm.trans ((congrArg E.read (HeapSlice.congr_apply k.h x).symm).trans
        (E.natural _ _))
    have := huniq _ ek
    exact Coalgebra.Hom.ext (Hom.ext fun x => DFunLike.congr_fun this x)
  choose f _ hf using unique
  exact (IsTerminal.ofUniqueHom f (fun S g => hf S g trivial)).hasTerminal

end Proofs
end Silmaril.SSA.NominalResumptions
