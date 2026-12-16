module

public import Silmaril.SSA.NominalResumptions.Unrestricted
public import Silmaril.SSA.NominalResumptions.AccessibleExtension
import Silmaril.Proofs.SSA.NominalResumptions.Unrestricted

@[expose] public section

namespace Silmaril.SSA.NominalResumptions

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits

open ResumptionModel Endofunctor
variable {A : Type}

/-- An equivariant isomorphism restricts to a bijection on fixed
points. Cantor and Lambek therefore exclude a final coalgebra. -/
theorem no_terminal_of_powersets (G : NomSet A ⥤ NomSet A)
    (h : ∀ Y : NomSet A, Nonempty (Set (Static A Y) ↪ Static A (G.obj Y))) :
    ¬ HasTerminal (Coalgebra G) :=
  Proofs.no_terminal_of_powersets G h

namespace Early

variable [DecidableEq A] [Infinite A] {H : NomSet A} {fit : Compatibility H}
  {p : H} (hp : Neutral fit p) (fixed : Bool) (Fml X Y : NomSet A)

/-- The union over all bounds is realized by a single bound that
depends on the result type. -/
theorem allCodes_iff (s : (frames fit Empty fixed).Data X) :
    (frames fit (AllCodes H X) fixed).Legal s ↔ ∃ K : Type, (frames fit K fixed).Legal s :=
  ⟨fun h => ⟨_, h⟩, fun ⟨K, h⟩ => Proofs.legal_allCodes K fixed h⟩

include hp

/-- Encode any equivariant choice of results by exits on every nonempty
word at the neutral part. The singleton word recovers the choice. -/
theorem invariantChoices :
    Nonempty (HeapSlice.Predicate Y ↪ Static A ((unrestricted fit fixed).obj Y)) :=
  Proofs.invariantChoices hp fixed Y

/-- Use join nodes over all atom names. Neither the annotations nor
the return type need an inhabitant. -/
theorem layerChoices :
    Nonempty (Set (Static A Y) ↪ Static A ((heads Fml X ⋙ unrestricted fit fixed).obj Y)) :=
  Proofs.layerChoices hp Fml X Y fixed

theorem unrestricted_no_final :
    ¬ HasTerminal (Coalgebra (heads Fml X ⋙ unrestricted fit fixed)) :=
  no_terminal_of_powersets _ (layerChoices hp fixed Fml X)

theorem unrestricted_layer_not_accessible :
    ¬ (heads Fml X ⋙ unrestricted fit fixed).IsAccessible.{0} :=
  fun _ => unrestricted_no_final hp fixed Fml X (accessible_hasTerminal _)

theorem unrestricted_not_accessible : ¬ (unrestricted fit fixed).IsAccessible.{0} := by
  intro h
  have := heads_accessible (empty A) (empty A)
  exact unrestricted_layer_not_accessible hp fixed (empty A) (empty A) inferInstance

/-- No bound independent of results covers all legal frame families.
This does not concern the smaller family projected from a given tree. -/
theorem no_uniform_bound (K : Type) :
    ¬ (∀ X, Function.Surjective ((inclusion fit fixed K).app X)) := by
  intro h
  obtain ⟨κ, _, _⟩ := (accessible fit K fixed).1.exists_cardinal
  exact unrestricted_not_accessible hp fixed
    ⟨κ, inferInstance, Functor.isCardinalAccessible_of_natIso (isoOfUniformBound fit fixed K h) κ⟩

end Early

end Silmaril.SSA.NominalResumptions
