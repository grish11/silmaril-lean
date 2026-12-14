module

public import Silmaril.Semantics.BrookesRA.Memory.Defs

import Silmaril.Proofs.Semantics.BrookesRA.Memory.Basic

public section

namespace Silmaril.Semantics.BrookesRA

variable {L V : Type} {a b : View L} {μ : Memory L V} {n e : Message L V}

theorem initial_down (h : Initial a μ) : down a μ :=
  Proofs.initial_down h

theorem initial_wellFormed (h : Initial a μ) : WellFormed μ :=
  Proofs.initial_wellFormed h

theorem same_time (h : WellFormed μ) (hn : n ∈ μ) (he : e ∈ μ)
    (hl : n.loc = e.loc) (ht : n.time = e.time) : n = e :=
  Proofs.same_time h hn he hl ht

theorem pointed_le (h : WellFormed μ) (ha : down a μ) (hn : n ∈ μ)
    (hp : points a n) : n.view ≤ a :=
  Proofs.pointed_le h ha hn hp

/-- Proposition 6.5(1), also for the empty path. -/
theorem path_le (h : WellFormed μ) (path : Relation.ReflTransGen (edge μ) n e) :
    e.view ≤ n.view :=
  Proofs.path_le h path

/-- Joining the children of a fork or acquiring a release keeps pointers downward. -/
theorem join_down (ha : down a μ) (hb : down b μ) : down (join a b) μ :=
  Proofs.join_down ha hb

end Silmaril.Semantics.BrookesRA
