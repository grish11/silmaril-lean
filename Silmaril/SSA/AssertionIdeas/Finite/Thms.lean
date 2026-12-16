module

public import Silmaril.SSA.AssertionIdeas.Finite.Defs
import Silmaril.Proofs.SSA.AssertionIdeas.Finite.Thms

/-! # Deciding the original equation for finite flowcharts -/

public section
namespace Silmaril.SSA.AssertionIdeas.Finite

open Silmaril.SSA.AssertionIdeas Silmaril.SSA.AssertionIdeas.Finite
open Silmaril.SSA.AssertionPowerset Silmaril.Relational.UB

variable {H X Y : Type}

/-- A uniform bound, independent of the postcondition, number of
exits, nondeterminism and initial state. -/
theorem bounded [Fintype H] [Fintype X] (c : X → Beh H (Y ⊕ X)) (x : X) :
    dagger c x = approx c (Fintype.card (X × H)) x :=
  Proofs.SSA.AssertionIdeas.Finite.bounded c x

end Silmaril.SSA.AssertionIdeas.Finite
