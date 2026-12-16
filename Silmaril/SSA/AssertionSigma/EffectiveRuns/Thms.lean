module

public import Silmaril.SSA.AssertionSigma.Predicates.Thms
import Silmaril.Proofs.SSA.AssertionSigma.EffectiveRuns

/-! # Semidecidable observations of effective finite reachability -/

public section

namespace Silmaril.SSA.AssertionSigma

universe u

variable {X Y U : Type u} [Primcodable X] [Primcodable Y] [Primcodable U]

/-- There is no bound on the number of branches or the length of a successful run. -/
theorem enumerable_runs (f : X → Set (Y ⊕ X)) (h : REPred (fun p : X × (Y ⊕ X) => p.2 ∈ f p.1)) :
    REPred (fun p : X × Y => p.2 ∈ runs f p.1) :=
  Proofs.enumerable_runs f h

theorem enumerable_observable (r : X → Set Y) (hr : REPred (fun z : X × Y => z.2 ∈ r z.1)) :
    Observable (enumerable X) (enumerable Y) r :=
  Proofs.enumerable_observable r hr

theorem enumerable_context (r : X → Set Y) (hr : REPred (fun z : X × Y => z.2 ∈ r z.1))
    {Q : Set (Y × U)} (hq : Q ∈ enumerable (Y × U)) :
    {p : X × U | ∃ y ∈ r p.1, (y, p.2) ∈ Q} ∈ enumerable (X × U) :=
  Proofs.enumerable_context r hr hq

/-- Preserving observations parameterized by the exit type detects joint
semidecidability of the outcome relation. -/
theorem enumerable_graph_iff (r : X → Set Y) :
    REPred (fun z : X × Y => z.2 ∈ r z.1) ↔
      ∀ Q ∈ enumerable (Y × Y), {p : X × Y | ∃ y ∈ r p.1, (y, p.2) ∈ Q} ∈ enumerable (X × Y) :=
  Proofs.enumerable_graph_iff r

/-- Use with `may_iff_variant` or `liberal_iff_invariant` without assuming
closure of semidecidable tests under arbitrary increasing unions. -/
theorem observable_effective_loop (f : X → Set (Y ⊕ X))
    (h : REPred (fun p : X × (Y ⊕ X) => p.2 ∈ f p.1)) :
    Observable (enumerable X) (enumerable Y) (runs f) :=
  enumerable_observable _ (enumerable_runs f h)

end Silmaril.SSA.AssertionSigma
