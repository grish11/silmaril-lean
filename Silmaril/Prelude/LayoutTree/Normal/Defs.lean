module

public import Init.Data.List.OfFn

/-! # Ordered products and alternatives

The index of a disjunct records only the branches taken. Products choose
independently at each position, including repeated copies of the same tree.
-/

@[expose] public section
namespace Silmaril.LayoutTree

variable {α : Type}

/-- An ordered conjunction. Empty and singleton products are allowed. -/
inductive Conj (α : Type) where
  | leaf (x : α)
  | all (n : Nat) (children : Fin n → Conj α)

def Conj.ofList (xs : List (Conj α)) : Conj α := .all xs.length xs.get

def Conj.flatten : Conj α → List α
  | .leaf x => [x]
  | .all _ cs => (List.ofFn fun i => (cs i).flatten).flatten

/-- A top-level union indexed by any type. Equal payloads need not have equal IDs. -/
structure DNF (α : Type) where
  Index : Type
  term : Index → Conj α

def DNF.singleton (c : Conj α) : DNF α := ⟨Unit, fun _ => c⟩
def DNF.ofFn {n : Nat} (f : Fin n → Conj α) : DNF α := ⟨Fin n, f⟩
def DNF.ofList (cs : List (Conj α)) : DNF α := .ofFn cs.get

/-- Flatten just the requested struct. -/
def DNF.flatten (d : DNF α) (i : d.Index) : List α := (d.term i).flatten

/-- Products and sums may alternate at arbitrary depth. -/
inductive General (α : Type) where
  | leaf (x : α)
  | all (n : Nat) (children : Fin n → General α)
  | any (n : Nat) (children : Fin n → General α)

def General.allOfList (cs : List (General α)) : General α := .all cs.length cs.get
def General.anyOfList (cs : List (General α)) : General α := .any cs.length cs.get

def Conj.general : Conj α → General α
  | .leaf x => .leaf x
  | .all n cs => .all n fun i => (cs i).general

/-- Exactly one selection per visited union. An empty union has no selection. -/
inductive Choice : General α → Type where
  | leaf {x : α} : Choice (.leaf x)
  | all {n : Nat} {cs : Fin n → General α} (choices : ∀ i, Choice (cs i)) : Choice (.all n cs)
  | any {n : Nat} {cs : Fin n → General α} (i : Fin n) (next : Choice (cs i)) : Choice (.any n cs)

def Choice.term {g : General α} : Choice g → Conj α
  | .leaf (x := x) => .leaf x
  | .all (n := n) cs => .all n fun i => (cs i).term
  | .any _ c => c.term

def General.dnf (g : General α) : DNF α := ⟨Choice g, Choice.term⟩

namespace Indexed

variable {n : Nat} {β : Fin n → Type}

/-- A cached dependent lookup. The stored index recovers its type. -/
def read (v : Vector (Sigma β) n) (h : ∀ i : Fin n, v[i.val].1 = i) (i : Fin n) : β i :=
  h i ▸ v[i.val].2

@[simp] theorem read_ofFn (f : ∀ i, β i) (h) :
    read (Vector.ofFn fun i => ⟨i, f i⟩) h = f := by
  funext i
  have eq (s : Sigma β) (e : s = ⟨i, f i⟩) (p : s.1 = i) : (p ▸ s.2) = f i := by subst s; rfl
  exact eq _ (by simp) _

/-- Materialize the vector before building the lookup function, so a child
is evaluated once even when its result is checked and then read. -/
def collect? (f : ∀ i, Option (β i)) : Option (∀ i, β i) :=
  let v := Vector.ofFn (fun i => (⟨i, f i⟩ : (j : Fin n) × Option (β j)))
  let get := read v (by simp [v])
  if h : ∀ i, (get i).isSome then some fun i => (get i).get (h i) else none

@[simp] theorem collect_some (f : ∀ i, β i) : collect? (fun i => some (f i)) = some f := by
  simp [collect?]

end Indexed

/-- The selector receives the structural path to a union. Invalid choices
reject the whole selection. Inactive arms are never selected. -/
def General.choose? (g : General α) (pick : List Nat → Nat) : Option (Choice g) :=
  match g with
  | .leaf _ => some .leaf
  | .all _ cs =>
    (Indexed.collect? fun i => (cs i).choose? (fun path => pick (i.val :: path))).map Choice.all
  | .any n cs =>
    let i := pick []
    if h : i < n then
      ((cs ⟨i, h⟩).choose? (fun path => pick (i :: path))).map (Choice.any ⟨i, h⟩)
    else none

/-- Recover the arm number at each visited union. Unused paths default to zero. -/
def Choice.arm {g : General α} (c : Choice g) (path : List Nat) : Nat :=
  match c with
  | .leaf => 0
  | .all (n := n) cs =>
    match path with
    | i :: rest => if h : i < n then (cs ⟨i, h⟩).arm rest else 0
    | [] => 0
  | .any i sub =>
    match path with
    | [] => i
    | j :: rest => if j = i.val then sub.arm rest else 0

/-- Independent semantics in terms of ordered lists, preserving multiplicity. -/
def General.Derives : General α → List α → Prop
  | .leaf x, xs => xs = [x]
  | .all n cs, xs => ∃ parts : Fin n → List α,
      (∀ i, (cs i).Derives (parts i)) ∧ xs = (List.ofFn parts).flatten
  | .any _ cs, xs => ∃ i, (cs i).Derives xs

end Silmaril.LayoutTree
