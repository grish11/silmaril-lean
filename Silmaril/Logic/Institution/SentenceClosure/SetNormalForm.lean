module

public import Silmaril.Logic.Institution.SentenceClosure.InfinitaryNormalForm.Comparisons

/-!
# Positive normal forms as sets of sets

For atoms `α : Type u`, both forms use `Set (Set α) : Type u`. The depth
is fixed, so no recursive syntax with unrestricted powerset branching is
needed. A row is a clause in CNF or a term in DNF. Reordering or repeating
rows or atoms has no effect on the nested set. Renaming by direct image can
also identify distinct atoms and entire rows.

An empty CNF is true and an empty DNF is false. An empty clause makes a CNF
false and an empty term makes a DNF true.

The four forward comparisons inherit `Comparison.entails_iff` for arbitrary
premises. Use `Comparison.aligned` before `Comparison.coHom` when the
output universes differ. Subtype enumeration uses indices in `Type (max u i)`
at both levels. Taking ranges recovers the original sets exactly. Since
direct image can shrink the membership subtypes, we give evaluation and
entailment laws for enumeration without assuming structural naturality.
Enumeration need not restore the original indices.
-/

@[expose] public section

namespace Silmaril.Logic.Institution.SentenceClosure

universe u i m₁ m₂
variable {α β : Type u}

/-- A conjunction of arbitrary disjunctions. -/
def setCNF : Syntax.{u,u} := setDisjunctions.comp setConjunctions

/-- A disjunction of arbitrary conjunctions. -/
def setDNF : Syntax.{u,u} := setConjunctions.comp setDisjunctions

namespace SetNormalForm

@[simp] theorem cnf_empty (V : α → Prop) : setCNF.eval V (∅ : Set (Set α)) :=
  setAll_empty (setAny V)

@[simp] theorem dnf_empty (V : α → Prop) : ¬ setDNF.eval V (∅ : Set (Set α)) :=
  setAny_empty (setAll V)

theorem empty_clause (V : α → Prop) (s : Set (Set α)) (h : ∅ ∈ s) : ¬ setCNF.eval V s :=
  fun hv => setAny_empty V (hv (∅ : Set α) h)

theorem empty_term (V : α → Prop) (s : Set (Set α)) (h : ∅ ∈ s) : setDNF.eval V s :=
  ⟨(∅ : Set α), h, setAll_empty V⟩

/-- Coerce each row and the outer finset to sets. -/
def ofFinset (s : Finset (Finset α)) : Set (Set α) :=
  (fun t : Finset α => (t : Set α)) '' (s : Set (Finset α))

private theorem ofFinset_map [DecidableEq β] [nested : DecidableEq (Finset β)]
    (f : α → β) (s : Finset (Finset α)) :
    ofFinset (s.image (Finset.image f)) = Set.image f '' ofFinset s := by
  simp only [ofFinset, Finset.coe_image, Set.image_image]

/-- Take the range at both levels, forgetting occurrences. -/
def ofIndexed (x : InfinitaryNormalForm.Form.{u,i} α) : Set (Set α) :=
  Family.range '' x.range

private theorem ofIndexed_map (f : α → β) (x : InfinitaryNormalForm.Form.{u,i} α) :
    ofIndexed (InfinitaryNormalForm.map f x) = Set.image f '' ofIndexed x := by
  simp only [ofIndexed, InfinitaryNormalForm.map, Family.range_map, Set.image_image]

/-- On lists, indexing both layers before taking ranges gives the same sets
as forgetting order and multiplicity with the finite quotient. -/
theorem ofIndexed_ofLists [DecidableEq α] [DecidableEq (Finset α)] (xs : List (List α)) :
    ofIndexed (InfinitaryNormalForm.ofLists.{u,i} xs) =
      ofFinset (xs.map List.toFinset).toFinset := by
  ext s
  simp [ofIndexed, InfinitaryNormalForm.ofLists, Family.range_ofList, ofFinset]

end SetNormalForm

open SetNormalForm
open InfinitaryNormalForm (conjunctive disjunctive)

def finsetCNFToSet : Comparison (ofFragment Fragments.finsetCNF) setCNF.{u} where
  translate := ofFinset
  natural f x := by classical exact ofFinset_map (nested := Classical.decEq _) f x
  satisfaction V x := setAll_image _ (setAny V) _

def finsetDNFToSet : Comparison (ofFragment Fragments.finsetDNF) setDNF.{u} where
  translate := ofFinset
  natural f x := by classical exact ofFinset_map (nested := Classical.decEq _) f x
  satisfaction V x := setAny_image _ (setAll V) _

def indexedCNFToSet : Comparison conjunctive.{u,i} setCNF where
  translate := ofIndexed
  natural f x := by exact ofIndexed_map f x
  satisfaction V x :=
    (setAll_image _ _ _).trans ((Family.all_range _ x).trans
      (forall_congr' fun _ => Family.any_range V _))

def indexedDNFToSet : Comparison disjunctive.{u,i} setDNF where
  translate := ofIndexed
  natural f x := by exact ofIndexed_map f x
  satisfaction V x :=
    (setAny_image _ _ _).trans ((Family.any_range _ x).trans
      (exists_congr fun _ => Family.all_range V _))

/-- Enumerate both levels by membership subtypes lifted to the requested index universe. -/
def setToIndexed (s : Set (Set α)) : InfinitaryNormalForm.Form.{u,max u i} α :=
  let enumerate {A : Type u} (t : Set A) := (Family.ofSet t).reindex ULift.down.{i}
  Family.map enumerate (enumerate s)

@[simp] theorem ofIndexed_setToIndexed (s : Set (Set α)) :
    ofIndexed (setToIndexed.{u,i} s) = s := by
  simp only [ofIndexed, setToIndexed, Family.range_map, Set.image_image,
    Family.range_reindex _ ULift.down_surjective, Family.range_ofSet, Set.image_id']

theorem evalCNF_setToIndexed (V : α → Prop) (s : Set (Set α)) :
    conjunctive.eval V (setToIndexed.{u,i} s) ↔ setCNF.eval V s := by
  simpa only [indexedCNFToSet, ofIndexed_setToIndexed] using
    (indexedCNFToSet.satisfaction V (setToIndexed.{u,i} s)).symm

theorem evalDNF_setToIndexed (V : α → Prop) (s : Set (Set α)) :
    disjunctive.eval V (setToIndexed.{u,i} s) ↔ setDNF.eval V s := by
  simpa only [indexedDNFToSet, ofIndexed_setToIndexed] using
    (indexedDNFToSet.satisfaction V (setToIndexed.{u,i} s)).symm

variable (R : Room.{u,m₁,m₂}) (Γ : Set (Set (Set R.Sen))) (s : Set (Set R.Sen))

theorem entailsCNF_setToIndexed :
    (setCNF.room R).Entails Γ s ↔
      (conjunctive.room R).Entails (setToIndexed.{u,i} '' Γ) (setToIndexed s) :=
  Syntax.entails_iff_of_sat (F := setCNF) (G := conjunctive.{u,max u i}) R setToIndexed
    (fun M => evalCNF_setToIndexed (R.Sat M)) Γ s

theorem entailsDNF_setToIndexed :
    (setDNF.room R).Entails Γ s ↔
      (disjunctive.room R).Entails (setToIndexed.{u,i} '' Γ) (setToIndexed s) :=
  Syntax.entails_iff_of_sat (F := setDNF) (G := disjunctive.{u,max u i}) R setToIndexed
    (fun M => evalDNF_setToIndexed (R.Sat M)) Γ s

end Silmaril.Logic.Institution.SentenceClosure
