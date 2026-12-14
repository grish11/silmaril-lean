module

public import Silmaril.Logic.Institution.SentenceClosure.Basic

/-!
# Well-founded infinitary positive formulas

Each node chooses its own indexing type in `Type i`. Inductive trees allow
unbounded finite branch lengths and arbitrary branching in that universe.
Substitution retains every node index and is associative as syntax.
-/

@[expose] public section
namespace Silmaril.Logic.Institution.SentenceClosure
universe u v w i

/-- The successor on `i` accounts for storing an indexing type at each node. -/
inductive Tree (α : Type u) : Type (max u (i+1))
  | atom (a : α)
  | all (ι : Type i) (children : ι → Tree α)
  | any (ι : Type i) (children : ι → Tree α)

namespace Tree
variable {α : Type u} {β : Type v} {γ : Type w}

def eval (p : α → Prop) : Tree.{u,i} α → Prop
  | .atom a => p a
  | .all _ ts => ∀ j, eval p (ts j)
  | .any _ ts => ∃ j, eval p (ts j)

section Nodes
variable (p : α → Prop) {ι κ : Type i} (ts : ι → Tree.{u,i} α)

theorem eval_all_reindex {g : κ → ι} (hg : Function.Surjective g) :
    eval p (all κ (ts ∘ g)) ↔ eval p (all ι ts) :=
  ⟨fun h j => (hg j).elim fun k hk => hk ▸ h k, fun h k => h (g k)⟩

theorem eval_any_reindex {g : κ → ι} (hg : Function.Surjective g) :
    eval p (any κ (ts ∘ g)) ↔ eval p (any ι ts) :=
  ⟨fun ⟨k, h⟩ => ⟨g k, h⟩, fun ⟨j, h⟩ => (hg j).elim fun k hk =>
    ⟨k, show eval p (ts (g k)) from hk.symm ▸ h⟩⟩

variable {J : ι → Type i} (children : ∀ j, J j → Tree.{u,i} α)

/-- Combining adjacent nodes of the same polarity preserves truth.
It changes the shape of the tree. -/
theorem eval_all_all :
    eval p (all ι fun j => all (J j) (children j)) ↔
      eval p (all (Sigma J) fun x => children x.1 x.2) :=
  ⟨fun h x => h x.1 x.2, fun h j k => h ⟨j, k⟩⟩

theorem eval_any_any :
    eval p (any ι fun j => any (J j) (children j)) ↔
      eval p (any (Sigma J) fun x => children x.1 x.2) :=
  ⟨fun ⟨j, k, h⟩ => ⟨⟨j, k⟩, h⟩, fun ⟨x, h⟩ => ⟨x.1, x.2, h⟩⟩

end Nodes

def subst (f : α → Tree.{v,i} β) : Tree.{u,i} α → Tree.{v,i} β
  | .atom a => f a
  | .all ι ts => .all ι fun j => subst f (ts j)
  | .any ι ts => .any ι fun j => subst f (ts j)

def map (f : α → β) (t : Tree.{u,i} α) : Tree.{v,i} β :=
  subst (atom ∘ f) t

@[simp] theorem map_atom (f : α → β) (a : α) :
    map f (atom a : Tree.{u,i} α) = atom (f a) := rfl

@[simp] theorem map_all (f : α → β) (ι : Type i) (ts : ι → Tree.{u,i} α) :
    map f (all ι ts) = all ι (fun j => map f (ts j)) := rfl

@[simp] theorem map_any (f : α → β) (ι : Type i) (ts : ι → Tree.{u,i} α) :
    map f (any ι ts) = any ι (fun j => map f (ts j)) := rfl

@[simp] theorem subst_atom (f : α → Tree.{v,i} β) (a : α) :
    subst f (atom a) = f a := rfl

@[simp] theorem atom_subst (t : Tree.{u,i} α) : subst atom t = t := by
  induction t <;> simp [subst, *]

theorem subst_assoc (f : α → Tree.{v,i} β) (g : β → Tree.{w,i} γ) (t : Tree.{u,i} α) :
    subst g (subst f t) = subst (fun a => subst g (f a)) t := by
  induction t <;> simp [subst, *]

theorem eval_subst (f : α → Tree.{v,i} β) (p : β → Prop) (t : Tree.{u,i} α) :
    eval p (subst f t) ↔ eval (fun a => eval p (f a)) t := by
  induction t <;> simp [subst, eval, *]

@[simp] theorem map_id (t : Tree.{u,i} α) : map id t = t := atom_subst t

theorem map_comp (f : α → β) (g : β → γ) (t : Tree.{u,i} α) :
    map (g ∘ f) t = map g (map f t) :=
  (subst_assoc (atom ∘ f) (atom ∘ g) t).symm

theorem eval_map (f : α → β) (p : β → Prop) (t : Tree.{u,i} α) :
    eval p (map f t) ↔ eval (p ∘ f) t :=
  eval_subst (atom ∘ f) p t

theorem map_subst (f : α → Tree.{v,i} β) (g : β → γ) (t : Tree.{u,i} α) :
    map g (subst f t) = subst (fun a => map g (f a)) t :=
  subst_assoc f (atom ∘ g) t

theorem subst_map (f : α → β) (g : β → Tree.{w,i} γ) (t : Tree.{u,i} α) :
    subst g (map f t) = subst (g ∘ f) t :=
  subst_assoc (atom ∘ f) g t

/-- Graft a tree at each leaf. The outer tree has a larger atom type
but the same bound on branching as the inner trees. -/
def flatten (t : Tree.{max u (i+1),i} (Tree.{u,i} α)) : Tree.{u,i} α :=
  subst id t

theorem eval_flatten (p : α → Prop) (t : Tree.{max u (i+1),i} (Tree.{u,i} α)) :
    eval p (flatten t) ↔ eval (eval p) t :=
  eval_subst id p t

@[simp] theorem flatten_atom (t : Tree.{u,i} α) : flatten (atom t) = t := rfl

@[simp] theorem flatten_map_atom (t : Tree.{u,i} α) : flatten (map atom t) = t :=
  (subst_map atom id t).trans (atom_subst t)

theorem map_flatten (f : α → β) (t : Tree.{_,i} (Tree.{u,i} α)) :
    map f (flatten t) = flatten (map (map f) t) :=
  (map_subst id f t).trans (subst_map (map f) id t).symm

theorem flatten_assoc (t : Tree.{_,i} (Tree.{_,i} (Tree.{u,i} α))) :
    flatten (flatten t) = flatten (map flatten t) :=
  (subst_assoc id id t).trans (subst_map flatten id t).symm

end Tree

/-- The common institution lift keeps every model object, arrow and reduct. -/
def tree : Syntax.{u,max u (i+1)} :=
  ⟨Tree.{u,i}, Tree.map, Tree.eval, Tree.map_id, Tree.map_comp, Tree.eval_map⟩

def atomTree : Comparison (ofFragment Fragments.base) tree.{u,i} :=
  ⟨Tree.atom, fun _ _ => rfl, fun _ _ => Iff.rfl⟩

def flattenTree : Comparison (tree.{u,i}.comp tree.{_,i}) tree.{u,i} :=
  ⟨Tree.flatten, fun f t => (Tree.map_flatten f t).symm, Tree.eval_flatten⟩

variable (R : Room.{u,v,w}) {ι : Type i} (ts : ι → Tree.{u,i} R.Sen)
  (t : Tree.{u,i} R.Sen)

theorem tree_le_all :
    (sentencePreorder (tree.room R)).le t (.all ι ts) ↔
      ∀ j, (sentencePreorder (tree.room R)).le t (ts j) :=
  le_meet_iff (tree.room R) ts (.all ι ts) (fun _ => Iff.rfl) t

theorem tree_any_le :
    (sentencePreorder (tree.room R)).le (.any ι ts) t ↔
      ∀ j, (sentencePreorder (tree.room R)).le (ts j) t :=
  join_le_iff (tree.room R) ts (.any ι ts) (fun _ => Iff.rfl) t

end Silmaril.Logic.Institution.SentenceClosure
