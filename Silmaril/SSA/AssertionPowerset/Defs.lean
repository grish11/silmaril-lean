module

public import Mathlib.Order.BourbakiWitt
public import Silmaril.Semantics.Relational.UB.WP.Thms
public import Silmaril.SSA.Krishnaswami.Dom.ContMonad.Thms

/-!
# Assertion powersets

Neel Krishnaswami, *λ_lab with assertions: the calculus, powerset version*,
§6.1 and §7.2. This formalization uses Silmaril's catastrophic powerset
and the continuous monads from Krishnaswami's development.
-/

@[expose] public section

namespace Silmaril.SSA.AssertionPowerset

open Silmaril.Relational.UB

universe u
variable {H X Y : Type u}

/-- A fault is strictly above every set of returned values and final heaps.
The empty set records no return. There is no separate divergence flag. -/
abbrev Beh (H X : Type u) := H → Catastrophic (X × H)

def ret (x : X) : Beh H X := fun h => Catastrophic.pure (x, h)

/-- Any reachable fault takes precedence over all successful branches. -/
noncomputable def seq (c : Beh H X) (k : X → Beh H Y) : Beh H Y :=
  fun h => Catastrophic.bind (c h) fun p => k p.1 p.2

/-- Left exits terminate and right exits feed the next round. -/
noncomputable def approx (c : X → Beh H (Y ⊕ X)) : Nat → X → Beh H Y
  | 0 => ⊥
  | n + 1 => fun x => seq (c x) (Sum.elim ret (approx c n))

noncomputable def dagger (c : X → Beh H (Y ⊕ X)) : X → Beh H Y :=
  fun x h => ⨆ n, approx c n x h

end Silmaril.SSA.AssertionPowerset
