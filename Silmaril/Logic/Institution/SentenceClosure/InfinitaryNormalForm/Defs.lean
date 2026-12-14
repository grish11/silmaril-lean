module

public import Silmaril.Logic.Institution.SentenceClosure.Infinitary
public import Silmaril.Logic.Institution.SentenceClosure.Tree

/-!
# Indexed positive normal forms

Both levels retain occurrences. The outer indices enumerate clauses in CNF or
terms in DNF, and the inner indices enumerate atoms. The index types need not
be inhabited, finite, or equipped with decidable equality.
-/

@[expose] public section

namespace Silmaril.Logic.Institution.SentenceClosure.InfinitaryNormalForm

universe u v i j

/-- Both index types live in `Type i`, independently of the atom universe. -/
abbrev Form (α : Type u) : Type (max u (i + 1)) :=
  Family.{_,i} (Family.{u,i} α)

variable {α : Type u} {β : Type v}

/-- Rename atoms without changing either index. -/
def map (f : α → β) (x : Form.{u,i} α) : Form.{v,i} β :=
  Family.map (Family.map f) x

def evalCNF (p : α → Prop) (x : Form.{u,i} α) : Prop :=
  Family.all (Family.any p) x

def evalDNF (p : α → Prop) (x : Form.{u,i} α) : Prop :=
  Family.any (Family.all p) x

/-- Each new row selects one entry from every old row. Its index is the
full dependent product, including the unique empty selection when there
are no rows. An empty row makes this product empty. -/
def distribute (x : Form.{u,i} α) : Form.{u,i} α :=
  ⟨(a : x.Index) → (x.get a).Index, fun s =>
    ⟨x.Index, fun a => (x.get a).get (s a)⟩⟩

/-- Dual of `Classical.skolem`. Apply choice to the counterexamples and
use classical negation to exchange universal and existential quantifiers. -/
theorem exists_forall_iff {I : Type i} {J : I → Type j} (P : (a : I) → J a → Prop) :
    (∃ a, ∀ b, P a b) ↔ ∀ s : (a : I) → J a, ∃ a, P a (s a) := by
  simpa only [Classical.not_forall, not_exists, Classical.not_not] using
    (not_congr (Classical.skolem (p := fun a b => ¬ P a b)))

theorem evalDNF_distribute (p : α → Prop) (x : Form.{u,i} α) :
    evalDNF p (distribute x) ↔ evalCNF p x :=
  (Classical.skolem (p := fun a b => p ((x.get a).get b))).symm

theorem evalCNF_distribute (p : α → Prop) (x : Form.{u,i} α) :
    evalCNF p (distribute x) ↔ evalDNF p x :=
  (exists_forall_iff (fun a b => p ((x.get a).get b))).symm

theorem distribute_map (f : α → β) (x : Form.{u,i} α) :
    distribute (map f x) = map f (distribute x) := rfl

/-- Select one row from each child, then concatenate their atoms using
the dependent sum of their inner index types. -/
def product (xs : Family.{_,i} (Form.{u,i} α)) : Form.{u,i} α :=
  Family.map Family.flatten (distribute xs)

theorem evalCNF_product (p : α → Prop) (xs : Family.{_,i} (Form.{u,i} α)) :
    evalCNF p (product xs) ↔ Family.any (evalCNF p) xs :=
  (forall_congr' fun k => Family.any_flatten ((distribute xs).get k) p).trans
    (evalCNF_distribute (Family.any p) xs)

theorem evalDNF_product (p : α → Prop) (xs : Family.{_,i} (Form.{u,i} α)) :
    evalDNF p (product xs) ↔ Family.all (evalDNF p) xs :=
  (exists_congr fun k => Family.all_flatten ((distribute xs).get k) p).trans
    (evalDNF_distribute (Family.all p) xs)

/-- A single occurrence in a single row. -/
def atom (a : α) : Form.{u,i} α :=
  Family.singleton (Family.singleton a)

/-- Normalize by concatenating conjuncts and distributing disjunctions. -/
def cnf : Tree.{u,i} α → Form.{u,i} α
  | .atom a => atom a
  | .all I ts => Family.flatten ⟨I, fun k => cnf (ts k)⟩
  | .any I ts => product ⟨I, fun k => cnf (ts k)⟩

/-- Normalize by concatenating disjuncts and distributing conjunctions. -/
def dnf : Tree.{u,i} α → Form.{u,i} α
  | .atom a => atom a
  | .all I ts => product ⟨I, fun k => dnf (ts k)⟩
  | .any I ts => Family.flatten ⟨I, fun k => dnf (ts k)⟩

/-- Realize CNF with the original indices, without choosing an enumeration. -/
def realizeCNF (x : Form.{u,i} α) : Tree.{u,i} α :=
  .all x.Index fun k => .any (x.get k).Index fun l => .atom ((x.get k).get l)

/-- Realize DNF with the original indices. -/
def realizeDNF (x : Form.{u,i} α) : Tree.{u,i} α :=
  .any x.Index fun k => .all (x.get k).Index fun l => .atom ((x.get k).get l)

end Silmaril.Logic.Institution.SentenceClosure.InfinitaryNormalForm
