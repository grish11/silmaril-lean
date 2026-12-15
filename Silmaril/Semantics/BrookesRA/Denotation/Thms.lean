module

public import Silmaril.Semantics.BrookesRA.Denotation.Defs

import Silmaril.Proofs.Semantics.BrookesRA.Denotation.Basic

public section

namespace Silmaril.Semantics.BrookesRA

variable {L V X Y : Type} {M : Model} {P P' : Behavior L V M X}
  {Q Q' : Behavior L V M Y} {f g : X → Behavior L V M Y}

theorem bind_mono (hp : included P P') (hf : ∀ x, included (f x) (g x)) :
    included (bind P f) (bind P' g) :=
  Proofs.bind_mono hp hf

theorem parallel_mono (hp : included P P') (hq : included Q Q') :
    included (parallel P Q) (parallel P' Q') :=
  Proofs.parallel_mono hp hq

/-- An operational acquire of a visible release is admitted even though
the denotational seed reads only at the current pointer. -/
theorem acquire [Countable V] {μ : Memory L V} {a : View L} {n : Message L V}
    (h : WellFormed μ) (ha : down a μ) (hn : n ∈ μ) (visible : a n.loc ≤ n.time)
    (φ : V → Option V) (ro : φ n.val = none) :
    (rmw (M := .concrete) n.loc φ).accepts ⟨a, [(μ, μ)], join a n.view⟩ n.val :=
  Proofs.acquire h ha hn visible φ ro

end Silmaril.Semantics.BrookesRA
