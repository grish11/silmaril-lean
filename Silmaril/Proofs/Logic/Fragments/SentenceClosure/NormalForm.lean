module

public import Silmaril.Logic.Fragments.SentenceClosure.NormalForm.Defs

public section
namespace Silmaril.Logic.Fragments.Proofs
universe u
variable {A B : Type u}

private theorem all_append (V : A → Prop) (xs ys : List A) :
    all V (xs ++ ys) ↔ all V xs ∧ all V ys := by
  induction xs <;> simp_all [all, and_assoc]

private theorem any_append (V : A → Prop) (xs ys : List A) :
    any V (xs ++ ys) ↔ any V xs ∨ any V ys := by
  induction xs <;> simp_all [any, or_assoc]

private theorem all_cons (V : A → Prop) (a : A) (xs : List A) :
    all V (a :: xs) ↔ V a ∧ all V xs := by simp [all]

private theorem any_cons (V : A → Prop) (a : A) (xs : List A) :
    any V (a :: xs) ↔ V a ∨ any V xs := by simp [any]

private theorem cnf_row (V : A → Prop) (x : List A) (ys : CNF A) :
    all (any V) (ys.map (x ++ ·)) ↔ any V x ∨ all (any V) ys := by
  induction ys with
  | nil => simp [all]
  | cons y ys ih =>
    simp only [List.map_cons, all_cons, any_append, ih, or_and_left]

private theorem dnf_row (V : A → Prop) (x : List A) (ys : DNF A) :
    any (all V) (ys.map (x ++ ·)) ↔ all V x ∧ any (all V) ys := by
  induction ys with
  | nil => simp [any]
  | cons y ys ih =>
    simp only [List.map_cons, any_cons, all_append, ih, and_or_left]

theorem cnf_distribute (V : A → Prop) (xs ys : CNF A) :
    CNF.eval V (distribute xs ys) ↔ CNF.eval V xs ∨ CNF.eval V ys := by
  unfold CNF.eval distribute
  induction xs with
  | nil => simp [all]
  | cons x xs ih =>
    simp only [List.flatMap_cons, all_append, cnf_row, ih, all_cons, and_or_right]

theorem dnf_distribute (V : A → Prop) (xs ys : DNF A) :
    DNF.eval V (distribute xs ys) ↔ DNF.eval V xs ∧ DNF.eval V ys := by
  unfold DNF.eval distribute
  induction xs with
  | nil => simp [any]
  | cons x xs ih =>
    simp only [List.flatMap_cons, any_append, dnf_row, ih, any_cons, or_and_right]

theorem distribute_map (f : A → B) (xs ys : List (List A)) :
    distribute (xs.map (List.map f)) (ys.map (List.map f)) =
      (distribute xs ys).map (List.map f) := by
  simp [distribute, List.flatMap_map, List.map_flatMap, Function.comp_def]

theorem toCNF_eval (V : A → Prop) (p : Positive A) :
    CNF.eval V p.toCNF ↔ p.eval V := by
  induction p with
  | atom _ | truth | falsehood => simp [Positive.toCNF, Positive.eval, CNF.eval, all, any]
  | conj p q hp hq => exact (all_append ..).trans (and_congr hp hq)
  | disj p q hp hq => exact (cnf_distribute ..).trans (or_congr hp hq)

theorem toDNF_eval (V : A → Prop) (p : Positive A) :
    DNF.eval V p.toDNF ↔ p.eval V := by
  induction p with
  | atom _ | truth | falsehood => simp [Positive.toDNF, Positive.eval, DNF.eval, all, any]
  | conj p q hp hq => exact (dnf_distribute ..).trans (and_congr hp hq)
  | disj p q hp hq => exact (any_append ..).trans (or_congr hp hq)

theorem cnf_toPositive_eval (V : A → Prop) (xs : CNF A) :
    (CNF.toPositive xs).eval V ↔ CNF.eval V xs := by
  induction xs <;> simp_all [CNF.toPositive, CNF.eval, Positive.eval, disjunction_satisfaction, all]

theorem dnf_toPositive_eval (V : A → Prop) (xs : DNF A) :
    (DNF.toPositive xs).eval V ↔ DNF.eval V xs := by
  induction xs <;> simp_all [DNF.toPositive, DNF.eval, Positive.eval, conjunction_satisfaction, any]

end Silmaril.Logic.Fragments.Proofs
