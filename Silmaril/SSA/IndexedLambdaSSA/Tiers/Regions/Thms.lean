module

public import Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.Coherent
public import Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.Separation

/-! # Changing the spelling of primitive endpoints and typed regions together -/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions

open CategoryTheory CategoryTheory.Limits Silmaril.Isotope

variable {α ε : Type} (p q : Profile)

/-- Expand the primitive endpoints and quote them in the destination profile.
Both sides test the same typed control trees. -/
def Structural.compare :
    Signatures.reindex p (indexed p) ≅
      ((Signatures.equivalence p α ε).trans (Signatures.equivalence q α ε).symm).functor ⋙
        Signatures.reindex q (indexed q) :=
  Signatures.compare p q (iso p ≪≫ (iso q).symm)

variable {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]

noncomputable def coherentCompare [FreydCategory.CentralUnit J] :
    Signatures.reindex p (coherent J p) ≅
      ((Signatures.equivalence p α ε).trans (Signatures.equivalence q α ε).symm).functor ⋙
        Signatures.reindex q (coherent J q) :=
  Signatures.compare p q (coherentIso J p ≪≫ (coherentIso J q).symm)

noncomputable def orderedCompare :
    Signatures.reindex p (ordered J p) ≅
      ((Signatures.equivalence p α ε).trans (Signatures.equivalence q α ε).symm).functor ⋙
        Signatures.reindex q (ordered J q) :=
  Signatures.compare p q (orderedIso J p ≪≫ (orderedIso J q).symm)

end Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions
