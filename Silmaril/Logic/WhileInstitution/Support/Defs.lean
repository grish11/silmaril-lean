module

public import Silmaril.Logic.WhileInstitution.Effects.Defs
public import Silmaril.Semantics.While.Expressions.Defs

/-! # Syntactic WHILE support and fork conflicts

Lists retain repeated occurrences in tree order within each access kind.
They do not specify evaluation order, reachability or execution counts.
-/

@[expose] public section

namespace Silmaril.Logic.WhileInstitution.Support

open Silmaril.Semantics.While
open Effects (Kind)

universe u u' v w
variable {ι : Type u} {κ : Type u'} {V : Type v} {X : Type w}

/-- A finite enumeration for each access kind. Membership gives the footprint. -/
abbrev Occurrences (ι : Type u) := Kind → List ι

def support (a : Occurrences ι) : List ι := a .read ++ a .write

def rename (f : ι → κ) (a : Occurrences ι) : Occurrences κ :=
  fun k => (a k).map f

def valueReads : VExpr ι V → List ι
  | .val _ => []
  | .var x => [x]
  | .bin _ l r => valueReads l ++ valueReads r

def guardReads : BExpr ι V → List ι
  | .lit _ => []
  | .rel _ l r => valueReads l ++ valueReads r
  | .not b => guardReads b
  | .conn _ l r => guardReads l ++ guardReads r

def atomAccesses (extra : X → Occurrences ι) : Atom ι V X → Occurrences ι
  | .assign x e => fun | .read => valueReads e | .write => [x]
  | .extra a => extra a

/-- Both sides mention the identifier, and at least one writes it. -/
def Conflict (l r : Occurrences ι) (x : ι) : Prop :=
  (x ∈ l .write ∧ x ∈ support r) ∨ (x ∈ l .read ∧ x ∈ r .write)

instance [DecidableEq ι] (l r : Occurrences ι) (x : ι) : Decidable (Conflict l r x) := by
  unfold Conflict
  infer_instance

structure Summary (ι : Type u) where
  accesses : Occurrences ι
  /-- One pair of whole-branch footprints per explicit parallel node, in preorder. -/
  forks : List (Occurrences ι × Occurrences ι)

namespace Summary

def leaf (a : Occurrences ι) : Summary ι := ⟨a, []⟩

def join (l r : Summary ι) : Summary ι :=
  ⟨fun k => l.accesses k ++ r.accesses k, l.forks ++ r.forks⟩

def guarded (g : BExpr ι V) (s : Summary ι) : Summary ι :=
  join (leaf fun | .read => guardReads g | .write => []) s

def branch (g : BExpr ι V) (l r : Summary ι) : Summary ι := guarded g (join l r)

def fork (l r : Summary ι) : Summary ι :=
  let s := join l r
  { s with forks := (l.accesses, r.accesses) :: s.forks }

def map (f : ι → κ) (s : Summary ι) : Summary κ :=
  ⟨rename f s.accesses, s.forks.map (Prod.map (rename f) (rename f))⟩

/-- Only opposite sides of explicit forks are compared. -/
def Warns (s : Summary ι) (x : ι) : Prop :=
  ∃ p ∈ s.forks, Conflict p.1 p.2 x

/-- Bound the search to the left support at each fork. -/
def HasWarning (s : Summary ι) : Prop :=
  ∃ p ∈ s.forks, ∃ x ∈ support p.1, Conflict p.1 p.2 x

instance [DecidableEq ι] (s : Summary ι) (x : ι) : Decidable (s.Warns x) := by
  unfold Warns
  infer_instance

instance [DecidableEq ι] (s : Summary ι) : Decidable s.HasWarning := by
  unfold HasWarning
  infer_instance

/-- A sufficient backend obligation. Each concurrent pair on the same resource
is covered by opposite sides of some recorded fork, in either orientation. -/
def CoversConcurrent {T R : Type} (s : Summary R) (e : Effects.Execution T R) : Prop :=
  ∀ a b, e.Concurrent a b → e.resource a = e.resource b →
    ∃ l r, ((l, r) ∈ s.forks ∨ (r, l) ∈ s.forks) ∧
      e.resource a ∈ l (e.kind a) ∧ e.resource b ∈ r (e.kind b)

end Summary

/-- Visit both conditional arms and one copy of each loop guard and body. -/
def summarize (extra : X → Occurrences ι) : Program ι V X → Summary ι :=
  Syntax.Cmd.fold (Summary.leaf fun _ => []) (Summary.leaf ∘ atomAccesses extra)
    Summary.join Summary.branch Summary.guarded

def summarizePar (extra : X → Occurrences ι) : PProgram ι V X → Summary ι :=
  Syntax.PCmd.fold (Summary.leaf fun _ => []) (Summary.leaf ∘ atomAccesses extra)
    Summary.join Summary.branch Summary.guarded Summary.fork

end Silmaril.Logic.WhileInstitution.Support
