module

import Silmaril.Logic.Institution.SentenceClosure.Finite

/-! Test finite comparisons over arbitrary, independently sized model categories. -/

namespace Silmaril.Logic.Institution.SentenceClosure

open Fragments
universe w u v m₁ m₂
variable (A : Inst.{u,v,w,m₁,m₂}) (S : A.Sign) (R : Room.{w,m₁,m₂})

-- The original signature and model can be used in the lifted institution.
example (M : (A.I.obj S).Mod) (p : (A.I.obj S).Sen) :
    (((ofFragment disjunctions).inst A).I.obj S).Sat M [p] ↔ (A.I.obj S).Sat M p :=
  (disjunctionUnit A).satisfaction S M p

example (Γ : Set (A.I.obj S).Sen) (p : (A.I.obj S).Sen) :
    (A.I.obj S).Entails Γ p ↔
      (((ofFragment conjunctions).inst A).I.obj S).Entails ((fun a => [a]) '' Γ) [p] :=
  (ofTranslation atomConjunction).entails_iff (A.I.obj S) Γ p

example (M : (A.I.obj S).Mod) (p : (A.I.obj S).Sen) :
    (((ofFragment finsetConjunctions).inst A).I.obj S).Sat M ({p} : Finset _) ↔
      (A.I.obj S).Sat M p :=
  (finsetConjunctionUnit A).satisfaction S M p

-- Premise images may identify lists with repetitions or different orderings.
example (Γ : Set (List R.Sen)) (p : List R.Sen) :
    ((ofFragment conjunctions).room R).Entails Γ p ↔
      ((ofFragment finsetConjunctions).room R).Entails (conjunctionFinset.translate '' Γ)
        (conjunctionFinset.translate p) :=
  (ofTranslation conjunctionFinset).entails_iff R Γ p

example (Γ : Set (List (List R.Sen))) (p : List (List R.Sen)) :
    ((ofFragment disjunctions).room ((ofFragment disjunctions).room R)).Entails Γ p ↔
      ((ofFragment disjunctions).room R).Entails (List.flatten '' Γ) p.flatten :=
  (ofTranslation flattenDisjunction).entails_iff R Γ p

example (Γ : Set (Positive R.Sen)) (p : Positive R.Sen) :
    (positiveSyntax.room R).Entails Γ p ↔
      ((ofFragment cnf).room R).Entails (Positive.toCNF '' Γ) p.toCNF :=
  (ofTranslation positiveCNF).entails_iff R Γ p

example (Γ : Set (DNF R.Sen)) (p : DNF R.Sen) :
    ((ofFragment dnf).room R).Entails Γ p ↔
      (positiveSyntax.room R).Entails (DNF.toPositive '' Γ) (DNF.toPositive p) :=
  (ofTranslation dnfPositive).entails_iff R Γ p

-- A semantic map can read back even a quotient at both levels.
example (Γ : Set (Finset (Finset R.Sen))) (s : Finset (Finset R.Sen)) :
    let read := fun ss : Finset (Finset R.Sen) => CNF.toPositive (ss.toList.map Finset.toList)
    ((ofFragment finsetCNF).room R).Entails Γ s ↔
      (positiveSyntax.room R).Entails (read '' Γ) (read s) :=
  Syntax.entails_iff_of_sat (F := ofFragment finsetCNF) (G := positiveSyntax)
    R (fun ss => CNF.toPositive (ss.toList.map Finset.toList))
    (fun M => finsetCNF_toList (R.Sat M)) Γ s

end Silmaril.Logic.Institution.SentenceClosure
