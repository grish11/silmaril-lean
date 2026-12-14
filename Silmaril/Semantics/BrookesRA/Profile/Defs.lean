module

public import Silmaril.Semantics.BrookesRA.Derivation.Thms

/-! Comparisons at a common semantic result type. Higher-order types
can themselves mention the model, so they need a logical relation. -/

@[expose] public section

namespace Silmaril.Semantics.BrookesRA.Profile

variable {L V X : Type}

def abstracts (p : Behavior L V .concrete X) (q : Behavior L V .abstract X) : Prop :=
  ∀ t x, p.accepts t x → q.accepts t x

end Silmaril.Semantics.BrookesRA.Profile
