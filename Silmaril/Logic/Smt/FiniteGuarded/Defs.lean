module

public import Silmaril.Logic.Smt.Defs
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Pi

/-!
# Boolean finite guarded relations in the script SMT fragment

The encoding uses the evaluator in `Silmaril.Logic.Smt.Defs` directly.  A carrier
is `Fin n`, each event has a Boolean activity term, and each directed base edge
has a Boolean term.  An edge is masked at both endpoints before it participates
in a path.  `closure` is the positive path formula, bounded by the finite carrier
size.  The bound is the usual simple-path bound, so the formula has no reflexive
closure and inactive vertices cannot occur as endpoints or intermediates.

Names are generated from decimal indices.  A script using this API must declare
all generated names as `Bool` and must avoid collisions with any other names.
The API intentionally leaves declaration assembly to callers so it can be used
inside larger scripts.
-/

@[expose] public section

namespace Silmaril.Logic.Smt.FiniteGuarded

open Silmaril.Logic.Smt

abbrev Vertex (n : Nat) := Fin n
abbrev BoolTerm := Term

def and (a b : BoolTerm) : BoolTerm :=
  .app .and (.cons a (.cons b .nil))

def or (a b : BoolTerm) : BoolTerm :=
  .app .or (.cons a (.cons b .nil))

def andList : List BoolTerm → BoolTerm
  | [] => .bool true
  | [t] => t
  | t :: ts => and t (andList ts)

def orList : List BoolTerm → BoolTerm
  | [] => .bool false
  | [t] => t
  | t :: ts => or t (orList ts)

def activeName {n : Nat} (i : Vertex n) : String := "fg.active." ++ toString i.val

def edgeName {n : Nat} (a b : Vertex n) : String :=
  "fg.edge." ++ toString a.val ++ "." ++ toString b.val

def activeTerm {n : Nat} (i : Vertex n) : BoolTerm := .var (activeName i)

def edgeTerm {n : Nat} (a b : Vertex n) : BoolTerm := .var (edgeName a b)

def maskedEdge {n : Nat} (a b : Vertex n) : BoolTerm :=
  and (activeTerm a) (and (activeTerm b) (edgeTerm a b))

def pathTerm {n : Nat} : List (Vertex n) → BoolTerm
  | [] | [_] => .bool false
  | [a, b] => maskedEdge a b
  | a :: b :: rest => and (maskedEdge a b) (pathTerm (b :: rest))

noncomputable def intermediateLists (k : Nat) (n : Nat) : List (List (Vertex n)) :=
  ((Finset.univ : Finset (Fin k → Vertex n)).toList.map List.ofFn)

noncomputable def pathsOfLength {n : Nat} (a b : Vertex n) (k : Nat) : List BoolTerm :=
  (intermediateLists k n).map (fun middle => pathTerm (a :: middle ++ [b]))

noncomputable def closure {n : Nat} (a b : Vertex n) : BoolTerm :=
  orList ((List.range n).flatMap (pathsOfLength a b))

def activeDecls (n : Nat) : List (String × Ty) :=
  (List.finRange n).map fun i => (activeName i, .bool)

def edgeDecls (n : Nat) : List (String × Ty) :=
  (List.finRange n).flatMap fun a =>
    (List.finRange n).map fun b => (edgeName a b, .bool)

def declarations (n : Nat) : List (String × Ty) := activeDecls n ++ edgeDecls n

noncomputable def closureScript (n : Nat) (a b : Vertex n) : Script :=
  ⟨(declarations n).map (fun d => Cmd.declare d.1 d.2) ++
      [Cmd.assert (closure a b), Cmd.checkSat]⟩

def relation {n : Nat} (active : Vertex n → Bool) (base : Vertex n → Vertex n → Bool) :
    Vertex n → Vertex n → Prop :=
  fun a b => active a = true ∧ active b = true ∧ base a b = true

def pathRel {n : Nat} (r : Vertex n → Vertex n → Prop) : List (Vertex n) → Prop
  | [] | [_] => False
  | [a, b] => r a b
  | a :: b :: rest => r a b ∧ pathRel r (b :: rest)

def WellNamed (n : Nat) (Γ : List (String × Ty)) : Prop :=
  (∀ i : Vertex n, (activeName i, Ty.bool) ∈ Γ) ∧
  (∀ i j : Vertex n, (edgeName i j, Ty.bool) ∈ Γ)

def BoundedPath {n : Nat} (r : Vertex n → Vertex n → Prop) (a b : Vertex n) : Prop :=
  ∃ k < n, ∃ middle : List (Vertex n), middle.length = k ∧
    pathRel r (a :: middle ++ [b])

noncomputable def assignment {n : Nat} (active : Vertex n → Bool) (base : Vertex n → Vertex n → Bool) : Model :=
  fun name =>
    if h : ∃ i, activeName i = name then .bool (active (Classical.choose h))
    else if h : ∃ a b, edgeName a b = name then .bool (base (Classical.choose h) (Classical.choose (Exists.choose_spec h)))
    else .bool false

end Silmaril.Logic.Smt.FiniteGuarded
