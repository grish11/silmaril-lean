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

theorem computes_row (r : Row H X) : Computes (row r) (denote r) :=
  Proofs.SSA.AssertionIdeas.Finite.computes_row r

theorem computes_pure (x : X) : Computes (pure (H := H) x) (ret x) :=
  Proofs.SSA.AssertionIdeas.Finite.computes_pure x

variable {f g : Query H X} {c d : Beh H X}

theorem Computes.bind {k : X → Query H Y} {e : X → Beh H Y} (ok : Computes f c)
    (next : ∀ x, Computes (k x) (e x)) : Computes (bind f k) (seq c e) :=
  Proofs.SSA.AssertionIdeas.Finite.Computes.bind ok next

theorem Computes.gate (ok : Computes f c) (p : H → Bool) :
    Computes (gate p f) (Ghost.guard {h | p h = true} c) :=
  Proofs.SSA.AssertionIdeas.Finite.Computes.gate ok p

theorem computes_loop [Fintype H] [Fintype X] {q : X → Query H (Y ⊕ X)} {b : X → Beh H (Y ⊕ X)}
    (ok : ∀ x, Computes (q x) (b x)) (x : X) : Computes (loop q x) (dagger b x) :=
  Proofs.SSA.AssertionIdeas.Finite.computes_loop ok x

/-- An executable decision procedure given implementations of the
queries. In particular, `computes_loop` and `computes_row` build
both tests from finite transition tables. -/
theorem check_iff [Fintype H] [Fintype X] [DecidableEq H] [DecidableEq X]
    (p : H → Bool) (q : X × H → Bool) (left : Computes f c) (right : Computes g d) :
    check p f g q = true ↔ Equation {h | p h = true} c d (fun x => {h | q (x, h) = true}) :=
  Proofs.SSA.AssertionIdeas.Finite.check_iff p q left right

theorem same_iff [Fintype H] [Fintype X] [DecidableEq H] [DecidableEq X]
    (left : Computes f c) (right : Computes g d) : same f g = true ↔ c = d :=
  Proofs.SSA.AssertionIdeas.Finite.same_iff left right

end Silmaril.SSA.AssertionIdeas.Finite
