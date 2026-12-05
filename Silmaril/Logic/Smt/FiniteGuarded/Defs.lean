module

public import Silmaril.Logic.Smt.Defs
public import Init.Data.List.OfFn

/-!
# Finite guarded relation terms in the script SMT fragment

The encoding is a Boolean Warshall closure over `Fin n`.  `baseTerms` masks each
base edge at both endpoints.  `throughTerms` is one Warshall pivot and
`warshallTerms` applies every finite pivot.  The term tree is deliberately
explicit.  Its size can grow exponentially when a stage is inlined, so callers
that need larger instances should assert each stage under a fresh declared name
and use those names as the next stage's terms.
-/

@[expose] public section
namespace Silmaril.Logic.Smt.FiniteGuarded
open Silmaril.Logic.Smt

abbrev Vertex (n : Nat) := Fin n
abbrev BoolTerm := Term
abbrev TermMatrix (n : Nat) := Vertex n → Vertex n → BoolTerm
abbrev BoolMatrix (n : Nat) := Vertex n → Vertex n → Bool

def and (a b : BoolTerm) : BoolTerm := .app .and (.cons a (.cons b .nil))
def or (a b : BoolTerm) : BoolTerm := .app .or (.cons a (.cons b .nil))
def activeName {n : Nat} (i : Vertex n) : String := "fg.active." ++ toString i.val
def edgeName {n : Nat} (a b : Vertex n) : String :=
  "fg.edge." ++ toString a.val ++ "." ++ toString b.val
def activeTerm {n : Nat} (i : Vertex n) : BoolTerm := .var (activeName i)
def edgeTerm {n : Nat} (a b : Vertex n) : BoolTerm := .var (edgeName a b)
def maskedEdge {n : Nat} (a b : Vertex n) : BoolTerm :=
  and (activeTerm a) (and (activeTerm b) (edgeTerm a b))
def baseTerms {n : Nat} : TermMatrix n := fun a b => maskedEdge a b
def throughTerms {n : Nat} (r : TermMatrix n) (k : Vertex n) : TermMatrix n :=
  fun a b => or (r a b) (and (r a k) (r k b))
def stages {n : Nat} : List (Vertex n) → TermMatrix n → TermMatrix n
  | [], r => r
  | k :: ks, r => stages ks (throughTerms r k)
def warshallTerms {n : Nat} : TermMatrix n → TermMatrix n :=
  stages (List.finRange n)
def closure {n : Nat} (a b : Vertex n) : BoolTerm := warshallTerms baseTerms a b

def boolThrough {n : Nat} (r : BoolMatrix n) (k : Vertex n) : BoolMatrix n :=
  fun a b => r a b || (r a k && r k b)
def boolStages {n : Nat} : List (Vertex n) → BoolMatrix n → BoolMatrix n
  | [], r => r
  | k :: ks, r => boolStages ks (boolThrough r k)
def boolWarshall {n : Nat} (r : BoolMatrix n) : BoolMatrix n :=
  boolStages (List.finRange n) r

def relation {n : Nat} (active : Vertex n → Bool) (base : Vertex n → Vertex n → Bool) :
    Vertex n → Vertex n → Prop :=
  fun a b => active a = true ∧ active b = true ∧ base a b = true

def activeDecls (n : Nat) : List (String × Ty) :=
  (List.finRange n).map fun i => (activeName i, .bool)
def edgeDecls (n : Nat) : List (String × Ty) :=
  (List.finRange n).flatMap fun a =>
    (List.finRange n).map fun b => (edgeName a b, .bool)
def declarations (n : Nat) : List (String × Ty) := activeDecls n ++ edgeDecls n
noncomputable def closureScript (n : Nat) (a b : Vertex n) : Script :=
  ⟨(declarations n).map (fun d => Cmd.declare d.1 d.2) ++
      [Cmd.assert (closure a b), Cmd.checkSat]⟩

def WellNamed (n : Nat) (Γ : List (String × Ty)) : Prop :=
  (∀ i : Vertex n, (activeName i, Ty.bool) ∈ Γ) ∧
  (∀ i j : Vertex n, (edgeName i j, Ty.bool) ∈ Γ)

end Silmaril.Logic.Smt.FiniteGuarded
