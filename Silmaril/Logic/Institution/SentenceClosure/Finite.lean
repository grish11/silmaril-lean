module

public import Silmaril.Logic.Institution.SentenceClosure.Formula
public import Silmaril.Logic.Fragments.SentenceClosure.NormalForm

/-! # Finite fragments over an arbitrary institution

Use `ofTranslation t` for each natural translation, including the quotient
and both directions of positive normalization. Its `coHom` retains signatures
and models. Its `sat_iff` and `entails_iff` apply at every signature.

Finset readback only compares truth in a fixed room. It gives entailment
equivalences even when a chosen enumeration fails to commute with renaming.
-/

@[expose] public section
namespace Silmaril.Logic.Institution.SentenceClosure

open Fragments
universe w u v m₁ m₂

/-- Nesting an outer fragment around an inner one composes the corresponding
syntax functors in application order. -/
theorem ofFragment_nest (F G : Fragment.{w}) :
    ofFragment (G.nest F) = (ofFragment F).comp (ofFragment G) := rfl

variable (A : Inst.{u,v,w,m₁,m₂})

theorem ofFragment_base_inst : (ofFragment base).inst A = A := rfl

theorem ofFragment_nest_inst (F G : Fragment.{w}) :
    (ofFragment (G.nest F)).inst A = (ofFragment G).inst ((ofFragment F).inst A) := rfl

/-! ## Singleton and homogeneous flattening -/

def conjunctionUnit : Inst.CoHom A ((ofFragment conjunctions).inst A) :=
  (ofTranslation atomConjunction).coHom A

def disjunctionUnit : Inst.CoHom A ((ofFragment disjunctions).inst A) :=
  (ofTranslation atomDisjunction).coHom A

def conjunctionMul : Inst.CoHom ((ofFragment conjunctions).inst ((ofFragment conjunctions).inst A))
    ((ofFragment conjunctions).inst A) :=
  (ofTranslation flattenConjunction).coHom A

def disjunctionMul : Inst.CoHom ((ofFragment disjunctions).inst ((ofFragment disjunctions).inst A))
    ((ofFragment disjunctions).inst A) :=
  (ofTranslation flattenDisjunction).coHom A

noncomputable def finsetConjunctionUnit : Inst.CoHom A ((ofFragment finsetConjunctions).inst A) :=
  (ofTranslation atomFinsetConjunction).coHom A

noncomputable def finsetDisjunctionUnit : Inst.CoHom A ((ofFragment finsetDisjunctions).inst A) :=
  (ofTranslation atomFinsetDisjunction).coHom A

noncomputable def finsetConjunctionMul :
    Inst.CoHom ((ofFragment finsetConjunctions).inst ((ofFragment finsetConjunctions).inst A))
      ((ofFragment finsetConjunctions).inst A) :=
  (ofTranslation flattenFinsetConjunction).coHom A

noncomputable def finsetDisjunctionMul :
    Inst.CoHom ((ofFragment finsetDisjunctions).inst ((ofFragment finsetDisjunctions).inst A))
      ((ofFragment finsetDisjunctions).inst A) :=
  (ofTranslation flattenFinsetDisjunction).coHom A

/-! ## Semantic readback

Use any representative supplied by `Finset.toList`. The comparison below
does not require a natural enumeration or decidable equality on sentences.
-/

variable (R : Room.{w,m₁,m₂})

theorem finsetConjunction_entails_iff (Γ : Set (Finset R.Sen)) (s : Finset R.Sen) :
    ((ofFragment finsetConjunctions).room R).Entails Γ s ↔
      (positiveSyntax.room R).Entails ((conjunction ∘ Finset.toList) '' Γ)
        (conjunction s.toList) :=
  Syntax.entails_iff_of_sat (F := ofFragment finsetConjunctions) (G := positiveSyntax)
    R (conjunction ∘ Finset.toList) (fun M => conjunction_toList (R.Sat M)) Γ s

theorem finsetDisjunction_entails_iff (Γ : Set (Finset R.Sen)) (s : Finset R.Sen) :
    ((ofFragment finsetDisjunctions).room R).Entails Γ s ↔
      (positiveSyntax.room R).Entails ((disjunction ∘ Finset.toList) '' Γ)
        (disjunction s.toList) :=
  Syntax.entails_iff_of_sat (F := ofFragment finsetDisjunctions) (G := positiveSyntax)
    R (disjunction ∘ Finset.toList) (fun M => disjunction_toList (R.Sat M)) Γ s

end Silmaril.Logic.Institution.SentenceClosure
