module

public import Silmaril.SSA.IndexedLambdaSSA.Tiers.Transport
public import Silmaril.SSA.IndexedLambdaSSA.Institution.Signatures

/-! # Exact lower-tier institutions on primitive and ordered signatures -/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Tiers

open Silmaril.Isotope CategoryTheory
open Semantics

universe u v

variable (p q : Profile) {α ε ν : Type u} [DecidableEq ν] (Γ : Ctx ν (Ty α))

/-- Vary both the term spelling and the spelling of primitive endpoints. -/
def Seq.compare :
    Signatures.reindex p (algebra p Γ) ≅
      ((Signatures.equivalence p α ε).trans (Signatures.equivalence q α ε).symm).functor ⋙
        Signatures.reindex q (algebra q Γ) :=
  Signatures.compare p q (algebraIso p Γ ≪≫ (algebraIso q Γ).symm)

def Case.compare :
    Signatures.reindex p (algebra p Γ) ≅
      ((Signatures.equivalence p α ε).trans (Signatures.equivalence q α ε).symm).functor ⋙
        Signatures.reindex q (algebra q Γ) :=
  Signatures.compare p q (algebraIso p Γ ≪≫ (algebraIso q Γ).symm)

variable (D : Ty α → Type v) [ProductModel D] [UnitModel D]

def Seq.compareRel :
    Signatures.reindex p (relational p Γ D) ≅
      ((Signatures.equivalence p α ε).trans (Signatures.equivalence q α ε).symm).functor ⋙
        Signatures.reindex q (relational q Γ D) :=
  Signatures.compare p q (relationalIso p Γ D ≪≫ (relationalIso q Γ D).symm)

def Case.compareRel [CoproductModel D] :
    Signatures.reindex p (relational p Γ D) ≅
      ((Signatures.equivalence p α ε).trans (Signatures.equivalence q α ε).symm).functor ⋙
        Signatures.reindex q (relational q Γ D) :=
  Signatures.compare p q (relationalIso p Γ D ≪≫ (relationalIso q Γ D).symm)

end Silmaril.SSA.IndexedLambdaSSA.Tiers
