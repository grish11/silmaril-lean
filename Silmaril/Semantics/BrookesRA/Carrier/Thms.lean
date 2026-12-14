module

public import Silmaril.Semantics.BrookesRA.Carrier.Defs

import Silmaril.Proofs.Semantics.BrookesRA.Carrier.Basic

public section

namespace Silmaril.Semantics.BrookesRA

variable {L V X : Type} {P : Frame L V → X → Prop}

theorem frame_countable [Finite L] [Countable V] : Countable (Frame L V) :=
  Proofs.frame_countable

theorem countable_iff [Finite L] [Countable V] :
    (traces P).Countable ↔ (results P).Countable :=
  Proofs.countable_iff

theorem saturate_small {M : Model} {R : Set X} (small : R.Countable)
    (bound : ∀ t x, P t x → x ∈ R) : (results (saturate M P)).Countable :=
  Proofs.saturate_small small bound

end Silmaril.Semantics.BrookesRA
