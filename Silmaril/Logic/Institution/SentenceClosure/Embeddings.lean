module

public import Silmaril.Logic.Fragments.SentenceClosure.Finite
public import Silmaril.Logic.Institution.SentenceClosure.Formula
public import Silmaril.Logic.Institution.SentenceClosure.Infinitary
public import Silmaril.Logic.Institution.SentenceClosure.Tree
import Mathlib.Data.Fintype.Card

/-!
# Finite and infinitary sentence comparisons

List positions and binary formula branches lift into any given index universe.
All comparisons commute with arbitrary atom maps and preserve and reflect
truth. Use `Comparison.entails_iff` for arbitrary theories or
`Comparison.aligned.coHom` to obtain a comorphism at a common universe.

The list and formula embeddings are injective. Finset inclusion is
`Finset.coe_injective`. Passing from a family to its range loses the positions.
-/

@[expose] public section
namespace Silmaril.Logic.Institution.SentenceClosure
open Fragments (Positive)
universe u v i
variable {α β : Type u}

namespace Family

/-- Keep the order and repetitions, including the zero-length case. -/
def ofList (xs : List α) : Family.{u,i} α :=
  ⟨ULift.{i} (Fin xs.length), fun j => xs.get j.down⟩

private theorem positions_eq {n m : Nat} (h : n = m) (f : Fin n → α) (g : Fin m → α)
    (he : ∀ j, f j = g (Fin.cast h j)) :
    (⟨ULift.{i} (Fin n), fun j => f j.down⟩ : Family.{u,i} α) =
      ⟨ULift.{i} (Fin m), fun j => g j.down⟩ := by
  subst m
  rw [show f = g from funext he]

/-- A change of atom universe leaves the lifted list positions unchanged. -/
theorem map_ofList {δ : Type v} (f : α → δ) (xs : List α) :
    map f (ofList.{u,i} xs) = ofList.{v,i} (xs.map f) := by
  symm
  apply positions_eq (List.length_map ..) (xs.map f).get (f ∘ xs.get)
  exact fun j => by simp

theorem ofList_map (f : α → β) (xs : List α) :
    ofList (xs.map f) = map f (ofList xs : Family.{u,i} α) :=
  (map_ofList f xs).symm

theorem range_ofList (xs : List α) :
    (ofList xs : Family.{u,i} α).range = {a | a ∈ xs} := by
  ext a
  exact ⟨fun ⟨j, h⟩ => h ▸ List.get_mem xs j.down,
    fun h => let ⟨j, hj⟩ := List.mem_iff_get.mp h; ⟨⟨j⟩, hj⟩⟩

@[simp] theorem all_ofList (p : α → Prop) (xs : List α) :
    all p (ofList.{u,i} xs) ↔ Fragments.all p xs := by
  rw [← all_range, range_ofList]
  rfl

@[simp] theorem any_ofList (p : α → Prop) (xs : List α) :
    any p (ofList.{u,i} xs) ↔ Fragments.any p xs := by
  rw [← any_range, range_ofList]
  rfl

private theorem positions_length {n m : Nat} (h : ULift.{i} (Fin n) = ULift.{i} (Fin m)) :
    n = m := by simpa using Fintype.card_congr (Equiv.cast h)

private theorem positions_get {n m : Nat} (f : Fin n → α) (g : Fin m → α) (e : n = m)
    (h : (⟨ULift.{i} (Fin n), fun j => f j.down⟩ : Family.{u,i} α) =
      ⟨ULift.{i} (Fin m), fun j => g j.down⟩) (k : Nat) (hn : k < n) (hm : k < m) :
    f ⟨k, hn⟩ = g ⟨k, hm⟩ := by
  subst m
  exact congrFun (eq_of_heq (Family.mk.inj h).2) ⟨⟨k, hn⟩⟩

theorem ofList_injective : Function.Injective (ofList : List α → Family.{u,i} α) := by
  intro xs ys h
  have e := positions_length (congrArg Index h)
  exact List.ext_get e (positions_get xs.get ys.get e h)

theorem range_ofList_toFinset [DecidableEq α] (xs : List α) :
    (ofList xs : Family.{u,i} α).range = (xs.toFinset : Set α) := by
  ext a
  simp [range_ofList]

end Family

def listFamilyConjunction :
    Comparison (ofFragment Fragments.conjunctions) familyConjunctions.{u,i} :=
  ⟨Family.ofList, Family.ofList_map, Family.all_ofList⟩

def listFamilyDisjunction :
    Comparison (ofFragment Fragments.disjunctions) familyDisjunctions.{u,i} :=
  ⟨Family.ofList, Family.ofList_map, Family.any_ofList⟩

open scoped Classical in
def finsetSetConjunction : Comparison (ofFragment Fragments.finsetConjunctions) setConjunctions.{u} :=
  ⟨fun {A} (s : Finset A) => (s : Set A), fun _ _ => Finset.coe_image, fun _ _ => Iff.rfl⟩

open scoped Classical in
def finsetSetDisjunction : Comparison (ofFragment Fragments.finsetDisjunctions) setDisjunctions.{u} :=
  ⟨fun {A} (s : Finset A) => (s : Set A), fun _ _ => Finset.coe_image, fun _ _ => Iff.rfl⟩

theorem coe_biUnion_id [DecidableEq α] (x : Finset (Finset α)) :
    (x.biUnion id : Set α) = ⋃₀ ((fun s : Finset α => (s : Set α)) '' (x : Set (Finset α))) := by
  rw [Set.sUnion_image, Finset.coe_biUnion]
  rfl

def familyConjunctionTree : Comparison familyConjunctions.{u,i} tree.{u,i} :=
  ⟨fun {A} (x : Family A) => .all x.Index (Tree.atom ∘ x.get),
    fun _ _ => rfl, fun _ _ => Iff.rfl⟩

def familyDisjunctionTree : Comparison familyDisjunctions.{u,i} tree.{u,i} :=
  ⟨fun {A} (x : Family A) => .any x.Index (Tree.atom ∘ x.get),
    fun _ _ => rfl, fun _ _ => Iff.rfl⟩

namespace Tree

/-- The two positions are ordered left (false) and right (true). -/
def branches (l r : Tree.{u,i} α) (j : ULift.{i} Bool) : Tree.{u,i} α :=
  cond j.down r l

/-- Represent constants by empty nodes and binary connectives by two children. -/
def ofPositive : Positive α → Tree.{u,i} α
  | .atom a => atom a
  | .truth => all PEmpty PEmpty.elim
  | .falsehood => any PEmpty PEmpty.elim
  | .conj l r => all _ (branches (ofPositive l) (ofPositive r))
  | .disj l r => any _ (branches (ofPositive l) (ofPositive r))

private theorem apply_branches {δ : Type*} (f : Tree.{u,i} α → Tree.{_,i} δ)
    (l r : Tree.{u,i} α) (j : ULift.{i} Bool) :
    f (branches l r j) = branches (f l) (f r) j := by
  cases j with | up b => cases b <;> rfl

theorem ofPositive_map (f : α → β) (p : Positive α) :
    ofPositive (p.map f) = map f (ofPositive p : Tree.{u,i} α) := by
  induction p <;> simp [ofPositive, Positive.map, apply_branches, *]
  all_goals exact funext fun j => j.elim

theorem eval_ofPositive (v : α → Prop) (p : Positive α) :
    eval v (ofPositive p : Tree.{u,i} α) ↔ p.eval v := by
  induction p <;> simp [ofPositive, Positive.eval, eval, branches, *]

theorem ofPositive_flatten (p : Positive (Positive α)) :
    ofPositive p.flatten = subst (ofPositive : Positive α → Tree.{u,i} α) (ofPositive p) := by
  induction p <;> simp [ofPositive, Positive.flatten, subst, apply_branches, *]
  all_goals exact funext fun j => j.elim

private theorem empty_ne_bool : PEmpty.{i+1} ≠ ULift.{i} Bool :=
  fun h => (h.symm ▸ (⟨false⟩ : ULift.{i} Bool) : PEmpty).elim

private theorem branches_inj {l r l' r' : Tree.{u,i} α} :
    branches l r = branches l' r' ↔ l = l' ∧ r = r' :=
  ⟨fun h => ⟨congrFun h ⟨false⟩, congrFun h ⟨true⟩⟩, fun ⟨h, h'⟩ => by rw [h, h']⟩

theorem ofPositive_injective : Function.Injective (ofPositive : Positive α → Tree.{u,i} α) := by
  intro p q h
  induction p generalizing q <;> cases q <;>
    simp_all [ofPositive, branches_inj, empty_ne_bool, Ne.symm empty_ne_bool] <;> aesop

end Tree

def positiveTree : Comparison positiveSyntax tree.{u,i} :=
  ⟨Tree.ofPositive, Tree.ofPositive_map, Tree.eval_ofPositive⟩

/-- Extend any translation to finite positive formulas, including
`Fragments.cnfPositive` and `Fragments.dnfPositive`, by the same tree embedding. -/
def viaPositive {F : Fragments.Fragment.{u}} (t : Fragments.Translation F Fragments.positive) :
    Comparison (ofFragment F) tree.{u,i} where
  translate p := Tree.ofPositive (t.translate p)
  natural f p := (congrArg Tree.ofPositive (t.natural f p)).trans
    (Tree.ofPositive_map f (t.translate p))
  satisfaction v p := (Tree.eval_ofPositive v (t.translate p)).trans (t.satisfaction v p)

end Silmaril.Logic.Institution.SentenceClosure
