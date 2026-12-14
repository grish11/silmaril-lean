module

public import Silmaril.Logic.Fragments.SentenceClosure.Finite

/-! # Ordered positive normal forms

A CNF is a conjunction of disjunctions. A DNF is a disjunction of
conjunctions. Atoms are arbitrary base sentences. Signs, if needed, belong
to the atom language. Both levels retain order and repetitions.

Distribution takes a Cartesian product in left-to-right order. Conversion
can increase size exponentially and performs no simplification.
-/

@[expose] public section
namespace Silmaril.Logic.Fragments

universe u
variable {A : Type u}

abbrev CNF (A : Type u) := Conjunction (Disjunction A)
abbrev DNF (A : Type u) := Disjunction (Conjunction A)

def cnf : Fragment.{u} := conjunctions.nest disjunctions
def dnf : Fragment.{u} := disjunctions.nest conjunctions

abbrev CNF.eval (V : A → Prop) (xs : CNF A) : Prop := all (any V) xs
abbrev DNF.eval (V : A → Prop) (xs : DNF A) : Prop := any (all V) xs

/-- Concatenate each left clause with each right clause. Also used for DNF terms. -/
def distribute (xs ys : List (List A)) : List (List A) :=
  xs.flatMap fun x => ys.map fun y => x ++ y

def Positive.toCNF : Positive A → CNF A
  | .atom a => [[a]]
  | .truth => []
  | .falsehood => [[]]
  | .conj p q => p.toCNF ++ q.toCNF
  | .disj p q => distribute p.toCNF q.toCNF

def Positive.toDNF : Positive A → DNF A
  | .atom a => [[a]]
  | .truth => [[]]
  | .falsehood => []
  | .conj p q => distribute p.toDNF q.toDNF
  | .disj p q => p.toDNF ++ q.toDNF

def CNF.toPositive : CNF A → Positive A
  | [] => .truth
  | x :: xs => .conj (disjunction x) (CNF.toPositive xs)

def DNF.toPositive : DNF A → Positive A
  | [] => .falsehood
  | x :: xs => .disj (conjunction x) (DNF.toPositive xs)

end Silmaril.Logic.Fragments
