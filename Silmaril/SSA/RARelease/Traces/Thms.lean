module

public import Silmaril.SSA.RARelease.Traces.Defs
import Silmaril.Proofs.SSA.RARelease.Traces

/-! Directional comparison with DKL, §9.5(g) of Krishnaswami's note. -/

@[expose] public section

namespace SSA.RARelease

open Traces Nom

variable {n : ℕ} {V X Y : Type} {P Q : Beh n V X} {F G : X → Beh n V Y}
  {p q : Program n V X}

/-- Concrete trace inclusion composes with further reads and writes. -/
theorem Traces.Incl.bind (inc : Incl P Q) (fg : ∀ x, Incl (F x) (G x)) :
    Incl (Traces.bind P F) (Traces.bind Q G) := Proofs.bind_mono inc fg

theorem Traces.Incl.close {R} (inc : Incl P Q) : Incl (Close R P) (Close R Q) :=
  Proofs.close_mono inc

/-- A read refinement retaining the whole plan suffices, even when the
environment adds messages between releases. -/
theorem prefix_concrete (inc : RADKL.Included p q) : Incl (concrete p) (concrete q) :=
  Proofs.lift_prefix inc

variable [Nominal ℕ V] [Nominal ℕ X] [Finite V] [Finite X]

/-- Testing all spaced histories suffices for the *original* exact order
on all compatible initial parts, with every compatible frame. -/
theorem spaced_iff :
    (raW ℕ V).Refines (compile p) (compile q) (RADKL.compatible n V) ↔
    ∀ μ a h, RADKL.Represents (n := n) (spaced μ) μ a h → (raW ℕ V).RefAt (compile p) (compile q) h :=
  Proofs.spaced_iff

/-- Main comparison. The conclusion includes traces with local writes
and arbitrarily many environment interruptions. -/
theorem refines_concrete (h : (raW ℕ V).Refines (compile p) (compile q) (RADKL.compatible n V)) :
    Incl (concrete p) (concrete q) := prefix_concrete (prefix_included h)

/-- Abstract trace inclusion in the retroactive presentation. -/
theorem refines_abstract (h : (raW ℕ V).Refines (compile p) (compile q) (RADKL.compatible n V)) :
    Incl (abstractDen p) (abstractDen q) := (refines_concrete h).close

end SSA.RARelease
