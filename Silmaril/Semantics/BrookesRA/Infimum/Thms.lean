module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.Bounds.Defs
public import Silmaril.Semantics.BrookesRA.Trace.Defs

import Silmaril.Proofs.Semantics.BrookesRA.Infimum.Basic
import Silmaril.Proofs.Semantics.BrookesRA.Infimum.Shuffle

/-! Memory-relative infima in Dvir, Kammar and Lahav,
[TOPLAS 2025](https://doi.org/10.1145/3715096), Proposition 6.7 and §7.2. -/

public section

namespace Silmaril.Semantics.BrookesRA

variable {L V : Type} {μ ρ σ : Memory L V} {a b c d : View L} {n e : Message L V}

/-- Proposition 6.7(1). -/
theorem minimal_of_points (h : WellFormed μ) (hn : n ∈ μ) (hm : minimal μ n)
    (he : e ∈ μ) (hp : points n.view e) : minimal μ e :=
  Proofs.minimal_of_points h hn hm he hp

/-- Proposition 6.7(2) for at least two locations. A second location puts
each minimum on a cycle of distinct messages, which survives extension. -/
theorem minimal_of_subset [Nontrivial L] (h : WellFormed μ) (hρ : WellFormed ρ)
    (hs : μ ⊆ ρ) (hn : n ∈ μ) (hm : minimal μ n) : minimal ρ n :=
  Proofs.minimal_of_subset h hρ hs hn hm

theorem exists_least_down (h : WellFormed μ) :
    ∃ c, down c μ ∧ ∀ d, down d μ → c ≤ d :=
  Proofs.exists_least_down h

/-- Finiteness of the messages suffices, with no finiteness instance on locations. -/
theorem finite_down (μ : Memory L V) : {d | down d μ}.Finite :=
  Proofs.finite_down μ

theorem infAt_unique (hc : infAt μ a b c) (hd : infAt μ a b d) : c = d :=
  Proofs.infAt_unique hc hd

/-- A downward fork view can advance to the infimum iff it is below both child views. -/
theorem infAt_iff : infAt μ a b c ↔
    down c μ ∧ ∀ d, down d μ → (d ≤ c ↔ d ≤ a ∧ d ≤ b) :=
  Proofs.infAt_iff

/-- Exact existence criterion, even if neither child points into the opening memory. -/
theorem existsUnique_infAt_iff :
    (∃! c, infAt μ a b c) ↔ ∃ d, down d μ ∧ d ≤ a ∧ d ≤ b :=
  Proofs.existsUnique_infAt_iff

/-- §7.2 writes the infimum as the pointwise supremum of the nonempty set
of downward lower bounds. This supremum is itself a downward lower bound. -/
theorem infAt_iff_isLUB :
    infAt μ a b c ↔ (∃ d, down d μ ∧ d ≤ a ∧ d ≤ b) ∧
      IsLUB {d | down d μ ∧ d ≤ a ∧ d ≤ b} c :=
  Proofs.infAt_iff_isLUB

/-- §7.2 for two views of the same memory, including the one-location case. -/
theorem existsUnique_infAt (h : WellFormed μ) (ha : down a μ) (hb : down b μ) :
    ∃! c, infAt μ a b c :=
  Proofs.existsUnique_infAt h ha hb

/-- For arbitrary child views, it suffices and is necessary that both
dominate the release view of any one minimal message of the opening memory. -/
theorem existsUnique_infAt_iff_minimal (h : WellFormed μ) (hn : n ∈ μ) (hm : minimal μ n) :
    (∃! c, infAt μ a b c) ↔ n.view ≤ a ∧ n.view ≤ b :=
  Proofs.existsUnique_infAt_iff_minimal h hn hm

/-- In a shuffle, the children's opening memories may extend the opening memory
of the interleaving. Neither view has to point into the latter. -/
theorem existsUnique_infAt_of_subsets [Nontrivial L] (h : WellFormed μ)
    (hρ : WellFormed ρ) (hσ : WellFormed σ) (hr : μ ⊆ ρ) (hs : μ ⊆ σ)
    (ha : down a ρ) (hb : down b σ) : ∃! c, infAt μ a b c :=
  Proofs.existsUnique_infAt_of_subsets h hρ hσ hr hs ha hb

/-- §7.2 for any interleaving of two valid frames that forms a chronicle.
No validity assumption on a frame with the proposed infimum is needed. -/
theorem existsUnique_infAt_of_shuffle [Nontrivial L] {s t : Frame L V} {w : Chronicle L V}
    (hs : Valid s) (ht : Valid t) (sh : Brookes.Shuffle s.word t.word w)
    (gaps : w.IsChain (fun p q => p.2 ⊆ q.1)) :
    ∃! c, infAt (opening w) s.first t.first c :=
  Proofs.existsUnique_infAt_of_shuffle hs ht sh gaps

end Silmaril.Semantics.BrookesRA
