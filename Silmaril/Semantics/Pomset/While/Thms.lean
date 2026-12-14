module

public import Silmaril.Semantics.Pomset.While.Defs
public import Silmaril.Semantics.Pomset.Thms
import Silmaril.Proofs.Semantics.Pomset.While.Progress

/-! # Occurrence progress in an infinite unrolling -/

public section

namespace Silmaril.Semantics.Pomset.While

universe u v

variable {L : Type v} {g : Bool → Language.{u} L} {C : Language.{u} L} {P : Pomset.{u} L}

/-- Even if a block is infinite and suppresses later blocks, the retained
carrier is infinite. Adapted from the SPARC unbuffering argument. -/
theorem omegaSeq_infinite {Q : ℕ → Pomset.{u} L} (hne : ∀ n, Nonempty (Q n).E) :
    ¬ Finite (omegaSeq Q).E :=
  Proofs.omegaSeq_infinite hne

/-- A true test contributes at least one occurrence. No finiteness or progress
assumption on the body is needed. -/
theorem unrollOmega_infinite (hg : ∀ B ∈ g true, Nonempty B.E) (h : P ∈ unrollOmega g C) :
    ¬ Finite P.E :=
  Proofs.unrollOmega_infinite hg h

end Silmaril.Semantics.Pomset.While
