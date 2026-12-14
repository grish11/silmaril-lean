module

public import Silmaril.Wasm.Execution.ForthFunctions.Models.Thms
public import Silmaril.Calculi.Forth.Institution.Semantics.Thms

/-! # Powerset and interaction-tree interpretations of linked Forth -/

@[expose] public section

namespace Silmaril.Wasm.Execution.ForthFunctions.Models

open Silmaril.Calculi Forth.Institution Forth.Denotation CategoryTheory
open scoped Elgot.Nondet

variable {N H : Type} {X Y : Forth.Alphabet}

/-- The existing Forth system of open operations, with finite Core invocations
as admissible replies. The linked model chooses a starting store separately. -/
def Linked.system (l : Linked N H) : System :=
  ⟨alphabet l, World H, l.rules, spec l.oracle l.ready.instance_⟩

def asSystem (m : Model X (@alphabet N H)) : Model X System.sig :=
  ⟨m.target.system, m.names⟩

theorem asSystem_reduct (m : Model Y (@alphabet N H)) (σ : X ⟶ Y) :
    asSystem (m.reduct σ) = (asSystem m).reduct σ := rfl

/-- The powerset least solution for possibly recursive Forth control. -/
def denoted : Reading N H := fun l ws xs r =>
  r ∈ₘ code l.rules (relational l.system.spec) ws (l.initial xs)

/-- Return paths in the open interaction tree, admitting only Core replies. -/
def treeReturns : Reading N H := fun l ws xs r =>
  Returns l.system.spec (tree l.rules (.start ws xs (l.initial xs).world)) r

theorem denoted_eq_operational : @denoted N H = operational :=
  funext fun l => funext fun ws => funext fun xs => funext fun r =>
    propext (mem_code l.rules l.system.spec ws (l.initial xs) r)

theorem treeReturns_eq_operational : @treeReturns N H = operational :=
  funext fun _ => funext fun _ => funext fun _ => funext fun _ => propext returns_iff

/-- Equations, refinements, model reducts and signature translations coincide. -/
theorem denoted_institution :
    (observe (@denoted N H)).institution = (observe (@computed N H)).institution := by
  rw [denoted_eq_operational, operational_eq_computed]

theorem typed_denoted_institution (k : Forth.TypedInstitution.Fragment) :
    (typed k (@denoted N H)).institution = (typed k (@computed N H)).institution := by
  rw [denoted_eq_operational, operational_eq_computed]

variable (m : Model X (@alphabet N H)) (ws : List X.Word) (xs : List Core.Val) (r : Answer H)

/-- Restrict the existing relational functor to the chosen initial store. -/
theorem finite_arrow_iff :
    (.ok (m.target.initial xs), r) ∈ ((asSystem m).finiteFunctor.map (arrow ws)).rel ↔
      (xs, r) ∈ m.behavior (observe computed) ws := by
  rw [← operational_eq_computed]
  exact ((asSystem m).finite_iff_rel ws (m.target.initial xs) r).symm

theorem tree_arrow_iff :
    Returns m.target.system.spec ((asSystem m).treeFunctor.map (arrow ws) (.ok (m.target.initial xs))) r ↔
      (xs, r) ∈ m.behavior (observe computed) ws := by
  rw [← operational_eq_computed]
  exact ((asSystem m).finite_iff_returns ws (m.target.initial xs) r).symm

end Silmaril.Wasm.Execution.ForthFunctions.Models
