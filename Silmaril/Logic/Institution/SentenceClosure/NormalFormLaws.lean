module

public import Silmaril.Logic.Institution.SentenceClosure.SemanticLaws
public import Silmaril.Logic.Institution.SentenceClosure.InfinitaryNormalForm.Comparisons

/-!
# Normalized flattening of positive normal forms

Realize both layers as trees, substitute, then normalize. The resulting
comparisons satisfy the valuation laws in `SemanticLaws`. Distribution
can change clause order depending on when substitution takes place.
-/

@[expose] public section
namespace Silmaril.Logic.Institution.SentenceClosure

universe w i m₁ m₂

open Fragments (base cnf dnf CNF DNF)

/-- Use the positive unit and substitution at both levels of a finite fragment. -/
def viaPositiveOperations {G : Fragments.Fragment.{w}}
    (read : Fragments.Translation G Fragments.positive)
    (write : Fragments.Translation Fragments.positive G) :
    Comparison (ofFragment base) (ofFragment G) ×
      Comparison ((ofFragment G).comp (ofFragment G)) (ofFragment G) :=
  Comparison.transport (ofTranslation Fragments.atomPositive) flattenComparison
    (ofTranslation read) (ofTranslation write)

def cnfUnit : Comparison (ofFragment base) (ofFragment cnf.{w}) :=
  (viaPositiveOperations Fragments.cnfPositive Fragments.positiveCNF).1

def cnfFlatten : Comparison ((ofFragment cnf).comp (ofFragment cnf)) (ofFragment cnf.{w}) :=
  (viaPositiveOperations Fragments.cnfPositive Fragments.positiveCNF).2

def dnfUnit : Comparison (ofFragment base) (ofFragment dnf.{w}) :=
  (viaPositiveOperations Fragments.dnfPositive Fragments.positiveDNF).1

def dnfFlatten : Comparison ((ofFragment dnf).comp (ofFragment dnf)) (ofFragment dnf.{w}) :=
  (viaPositiveOperations Fragments.dnfPositive Fragments.positiveDNF).2

/-- Flattening the inner layers first puts `[0, 3]` before `[1, 2]`.
Flattening the outer layers first reverses these two clauses. -/
theorem cnfFlatten_not_assoc :
    ∃ p : CNF (CNF (CNF Nat)),
      cnfFlatten.translate (cnf.map cnfFlatten.translate p) ≠
        cnfFlatten.translate (cnfFlatten.translate p) := by
  let a : CNF Nat := [[0], [1]]
  let b (n : Nat) : CNF Nat := [[n]]
  exact ⟨[[[[a]], [[b 2], [b 3]]]], (by decide :
    ([[0, 2], [0, 3], [1, 2], [1, 3]] : CNF Nat) ≠ [[0, 2], [1, 2], [0, 3], [1, 3]])⟩

/-- The two ordered outputs entail one another over every base room. -/
theorem cnfFlatten_assoc_entails (R : Room.{w,m₁,m₂}) (p : CNF (CNF (CNF R.Sen))) :
    let S := (ofFragment cnf).room R
    let x := cnfFlatten.translate (cnf.map cnfFlatten.translate p)
    let y := cnfFlatten.translate (cnfFlatten.translate p)
    S.Entails {x} y ∧ S.Entails {y} x :=
  (ofFragment cnf).mutual_entails_of_eval_iff R (cnfFlatten.eval_assoc p)

example {A : Type w} (p : DNF A) (V : A → Prop) :
    DNF.eval V (dnfFlatten.translate (dnf.map dnfUnit.translate p)) ↔ DNF.eval V p :=
  dnfFlatten.eval_right_unit dnfUnit p V

/-! ## Indexed normal forms

Fix the branching level `i`. At atom level `max w (i+1)` all three syntaxes
preserve size. Distribution may change the index types.
-/

namespace InfinitaryNormalForm

def cnfUnit : Comparison (ofFragment base) conjunctive.{max w (i+1),i} :=
  (Comparison.transport atomTree flattenTree cnfTree treeCNF).1

def cnfFlatten : Comparison (conjunctive.comp conjunctive) conjunctive.{max w (i+1),i} :=
  (Comparison.transport atomTree flattenTree cnfTree treeCNF).2

def dnfUnit : Comparison (ofFragment base) disjunctive.{max w (i+1),i} :=
  (Comparison.transport atomTree flattenTree dnfTree treeDNF).1

def dnfFlatten : Comparison (disjunctive.comp disjunctive) disjunctive.{max w (i+1),i} :=
  (Comparison.transport atomTree flattenTree dnfTree treeDNF).2

example {A : Type (max w (i+1))} (p : Form.{_,i} A) (V : A → Prop) :
    evalCNF V (cnfFlatten.{w,i}.translate (atom p)) ↔ evalCNF V p :=
  cnfFlatten.{w,i}.eval_left_unit cnfUnit.{w,i} p V

example (R : Room.{max w (i+1),m₁,m₂}) (p : (disjunctive.{_,i}.room R).Sen) :
    letI := sentencePreorder (disjunctive.{_,i}.room R)
    toAntisymmetrization (· ≤ ·) (dnfFlatten.{w,i}.translate (dnfUnit.{w,i}.translate p)) =
      toAntisymmetrization (· ≤ ·) p :=
  (sameSat_iff_quotient_eq (disjunctive.{_,i}.room R) _ p).mp fun M =>
    dnfFlatten.{w,i}.eval_left_unit dnfUnit.{w,i} p (R.Sat M)

end InfinitaryNormalForm
end Silmaril.Logic.Institution.SentenceClosure
