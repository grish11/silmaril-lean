module

public import Silmaril.Logic.Fragments.SentenceClosure.NormalForm.Defs
import Silmaril.Proofs.Logic.Fragments.SentenceClosure.NormalForm

/-! # Positive normal-form translations

All four translations commute with arbitrary maps of the atom language.
They preserve and reflect truth at every valuation. Normalizing a positive
formula and reading it back can change the formula tree.
-/

@[expose] public section
namespace Silmaril.Logic.Fragments

universe u
variable {A B : Type u}

@[simp] theorem CNF.eval_nil (V : A → Prop) : CNF.eval V [] := empty_conjunction _
@[simp] theorem DNF.eval_nil (V : A → Prop) : ¬ DNF.eval V [] := empty_disjunction _

theorem CNF.empty_clause (V : A → Prop) (xs : CNF A) (h : [] ∈ xs) :
    ¬ CNF.eval V xs := fun hx => empty_disjunction V (hx [] h)

theorem DNF.empty_term (V : A → Prop) (xs : DNF A) (h : [] ∈ xs) :
    DNF.eval V xs := ⟨[], h, empty_conjunction V⟩

theorem CNF.eval_distribute (V : A → Prop) (xs ys : CNF A) :
    CNF.eval V (distribute xs ys) ↔ CNF.eval V xs ∨ CNF.eval V ys :=
  Proofs.cnf_distribute V xs ys

theorem DNF.eval_distribute (V : A → Prop) (xs ys : DNF A) :
    DNF.eval V (distribute xs ys) ↔ DNF.eval V xs ∧ DNF.eval V ys :=
  Proofs.dnf_distribute V xs ys

theorem distribute_map (f : A → B) (xs ys : List (List A)) :
    distribute (xs.map (List.map f)) (ys.map (List.map f)) =
      (distribute xs ys).map (List.map f) :=
  Proofs.distribute_map f xs ys

theorem Positive.toCNF_map (f : A → B) (p : Positive A) :
    (p.map f).toCNF = p.toCNF.map (List.map f) := by
  induction p <;> simp_all [Positive.map, Positive.toCNF, distribute_map]

theorem Positive.toDNF_map (f : A → B) (p : Positive A) :
    (p.map f).toDNF = p.toDNF.map (List.map f) := by
  induction p <;> simp_all [Positive.map, Positive.toDNF, distribute_map]

theorem CNF.toPositive_map (f : A → B) (xs : CNF A) :
    CNF.toPositive (xs.map (List.map f)) = (CNF.toPositive xs).map f := by
  induction xs <;> simp_all [CNF.toPositive, Positive.map, disjunction_natural]

theorem DNF.toPositive_map (f : A → B) (xs : DNF A) :
    DNF.toPositive (xs.map (List.map f)) = (DNF.toPositive xs).map f := by
  induction xs <;> simp_all [DNF.toPositive, Positive.map, conjunction_natural]

@[simp] theorem Positive.eval_toCNF (V : A → Prop) (p : Positive A) :
    CNF.eval V p.toCNF ↔ p.eval V := Proofs.toCNF_eval V p

@[simp] theorem Positive.eval_toDNF (V : A → Prop) (p : Positive A) :
    DNF.eval V p.toDNF ↔ p.eval V := Proofs.toDNF_eval V p

@[simp] theorem CNF.eval_toPositive (V : A → Prop) (xs : CNF A) :
    (CNF.toPositive xs).eval V ↔ CNF.eval V xs := Proofs.cnf_toPositive_eval V xs

@[simp] theorem DNF.eval_toPositive (V : A → Prop) (xs : DNF A) :
    (DNF.toPositive xs).eval V ↔ DNF.eval V xs := Proofs.dnf_toPositive_eval V xs

def positiveCNF : Translation positive cnf :=
  ⟨Positive.toCNF, Positive.toCNF_map, Positive.eval_toCNF⟩

def positiveDNF : Translation positive dnf :=
  ⟨Positive.toDNF, Positive.toDNF_map, Positive.eval_toDNF⟩

def cnfPositive : Translation cnf positive :=
  ⟨CNF.toPositive, CNF.toPositive_map, CNF.eval_toPositive⟩

def dnfPositive : Translation dnf positive :=
  ⟨DNF.toPositive, DNF.toPositive_map, DNF.eval_toPositive⟩

@[simp] theorem disjunction_toCNF (xs : List A) : (disjunction xs).toCNF = [xs] := by
  induction xs <;> simp_all [disjunction, Positive.toCNF, distribute]

@[simp] theorem conjunction_toDNF (xs : List A) : (conjunction xs).toDNF = [xs] := by
  induction xs <;> simp_all [conjunction, Positive.toDNF, distribute]

/-- Reading and then normalizing recovers even the order and multiplicity of clauses. -/
@[simp] theorem CNF.toPositive_toCNF (xs : CNF A) : (CNF.toPositive xs).toCNF = xs := by
  induction xs <;> simp_all [CNF.toPositive, Positive.toCNF]

@[simp] theorem DNF.toPositive_toDNF (xs : DNF A) : (DNF.toPositive xs).toDNF = xs := by
  induction xs <;> simp_all [DNF.toPositive, Positive.toDNF]

/-! ## Forgetting order and multiplicity at both levels -/

noncomputable section

def finsetCNF : Fragment.{u} := finsetConjunctions.nest finsetDisjunctions
def finsetDNF : Fragment.{u} := finsetDisjunctions.nest finsetConjunctions

def cnfFinset : Translation cnf finsetCNF := conjunctionFinset.nest disjunctionFinset
def dnfFinset : Translation dnf finsetDNF := disjunctionFinset.nest conjunctionFinset

/-- Arbitrary list representatives suffice to read back truth. -/
theorem finsetCNF_toList (V : A → Prop) (ss : Finset (Finset A)) :
    (CNF.toPositive (ss.toList.map Finset.toList)).eval V ↔ finsetCNF.eval V ss := by
  change _ ↔ finsetAll (finsetAny V) ss
  simp [CNF.eval, all, any, finsetAll, finsetAny]

theorem finsetDNF_toList (V : A → Prop) (ss : Finset (Finset A)) :
    (DNF.toPositive (ss.toList.map Finset.toList)).eval V ↔ finsetDNF.eval V ss := by
  change _ ↔ finsetAny (finsetAll V) ss
  simp [DNF.eval, all, any, finsetAll, finsetAny]

end
end Silmaril.Logic.Fragments
