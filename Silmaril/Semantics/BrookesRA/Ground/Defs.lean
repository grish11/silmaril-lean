module

public import Silmaril.Semantics.BrookesRA.Source.Defs

@[expose] public section

namespace Silmaril.Semantics.BrookesRA

variable {L V X : Type} {M : Model}

/-- A finite, uninterrupted denotational observation with both endpoints retained. -/
def segment (a : View L) (μ : Memory L V) (b : View L) (ρ : Memory L V) : Frame L V :=
  ⟨a, [(μ, ρ)], b⟩

def Hits (P : Behavior L V M X) (a : View L) (μ : Memory L V)
    (b : View L) (ρ : Memory L V) (x : X) : Prop :=
  P.accepts (segment a μ b ρ) x

def Model.hasConcrete (M : Model) : Prop := M = .concrete ∨ M = .abstract

end Silmaril.Semantics.BrookesRA
