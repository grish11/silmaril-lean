module

public import Silmaril.Semantics.BrookesRA.Ground.Defs

import Silmaril.Proofs.Semantics.BrookesRA.Ground.Basic

public section

namespace Silmaril.Semantics.BrookesRA

variable {L V X Y : Type} {a b c d : View L} {μ ρ θ : Memory L V} {M : Model}
  {P : Behavior L V M X} {Q : Behavior L V M Y} {f : X → Behavior L V M Y} {x : X} {y : Y}

theorem idle_valid (h : WellFormed μ) (ha : down a μ) : Valid (idle a μ) :=
  Proofs.idle_valid h ha

theorem ret_hits (h : WellFormed μ) (ha : down a μ) (v : X) :
    Hits (ret (M := M) v) a μ a μ v :=
  Proofs.ret_hits h ha v

/-- Two successive memory transitions, allowing independent thread views. -/
theorem two_valid (h : Valid (segment a μ b ρ)) (k : Valid (segment d ρ c θ))
    (entry : a ≤ d) (exit : b ≤ c) :
    Valid ⟨a, [(μ, ρ), (ρ, θ)], c⟩ ∧ Valid (segment a μ c θ) :=
  Proofs.two_valid h k entry exit

theorem concrete_rule {s t : Frame L V} (h : M.hasConcrete) (r : Concrete s t) :
    rewrite M s t :=
  Proofs.concrete_rule h r

theorem bind_hits (m : M.hasConcrete) (h : Hits P a μ b ρ x) (k : Hits (f x) b ρ c θ y) :
    Hits (bind P f) a μ c θ y :=
  Proofs.bind_hits m h k

/-- One admissible schedule. The right thread starts with the original
view in the extended memory and finishes caught up with the left. -/
theorem parallel_hits (m : M.hasConcrete) (h : Hits P a μ b ρ x) (k : Hits Q a ρ c θ y)
    (exit : b ≤ c) : Hits (parallel P Q) a μ c θ (x, y) :=
  Proofs.parallel_hits m h k exit

end Silmaril.Semantics.BrookesRA
