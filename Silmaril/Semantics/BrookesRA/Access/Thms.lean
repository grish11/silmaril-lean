module

public import Silmaril.Semantics.BrookesRA.Access.Defs

import Silmaril.Proofs.Semantics.BrookesRA.Access.Basic

public section
noncomputable section

namespace Silmaril.Semantics.BrookesRA

open Classical
variable {L V : Type} {M : Model} {a : View L} {μ : Memory L V} {n e : Message L V}

theorem down_insert (h : down a μ) : down a (insert n μ) :=
  Proofs.down_insert h

theorem release_fresh (r : Release a μ n) : n ∉ μ :=
  Proofs.release_fresh r

theorem release_grows (r : Release a μ n) : a ≤ n.view :=
  Proofs.release_grows r

theorem release_down (ha : down a μ) (r : Release a μ n) : down n.view (insert n μ) :=
  Proofs.release_down ha r

/-- Old messages cannot point to the new timestamp. In particular no cycle
can use a newly added vertex. -/
theorem release_no_incoming (w : WellFormed μ) (r : Release a μ n) :
    ¬ edge (insert n μ) e n :=
  Proofs.release_no_incoming w r

theorem release_wellFormed (w : WellFormed μ) (ha : down a μ) (r : Release a μ n) :
    WellFormed (insert n μ) :=
  Proofs.release_wellFormed w ha r

theorem publish_valid (w : WellFormed μ) (ha : down a μ) (r : Release a μ n) :
    Valid (publish a μ n) :=
  Proofs.publish_valid w ha r

theorem store_hits (w : WellFormed μ) (ha : down a μ) (r : Release a μ n) :
    Hits (store (M := M) n.loc n.val) a μ n.view (insert n μ) () :=
  Proofs.store_hits w ha r

theorem rewind_hits {X : Type} {P : Behavior L V M X} {x : X} {b c : View L}
    {ρ : Memory L V} (m : M.hasConcrete) (ha : down a μ) (le : a ≤ b)
    (h : Hits P b μ c ρ x) : Hits P a μ c ρ x :=
  Proofs.rewind_hits m ha le h

/-- Fig. 9, updating RMW. Acquire first, then release into the interval
starting at the acquired timestamp. -/
theorem rmw_hits [Countable V] (m : M.hasConcrete) (w : WellFormed μ)
    (ha : down a μ) (hn : n ∈ μ) (visible : a n.loc ≤ n.time)
    (φ : V → Option V) (update : φ n.val = some e.val)
    (loc : e.loc = n.loc) (start : e.start = n.time) (r : Release (join a n.view) μ e) :
    Hits (rmw (M := M) n.loc φ) a μ e.view (insert e μ) n.val :=
  Proofs.rmw_hits m w ha hn visible φ update loc start r

theorem readonly_hits [Countable V] (m : M.hasConcrete) (w : WellFormed μ)
    (ha : down a μ) (hn : n ∈ μ) (visible : a n.loc ≤ n.time)
    (φ : V → Option V) (ro : φ n.val = none) :
    Hits (rmw (M := M) n.loc φ) a μ (join a n.view) μ n.val :=
  Proofs.readonly_hits m w ha hn visible φ ro

end Silmaril.Semantics.BrookesRA
