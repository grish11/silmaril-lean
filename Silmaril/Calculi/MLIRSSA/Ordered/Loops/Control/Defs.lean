module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Execution

/-! # Completed activations and resumable execution -/

@[expose] public section

namespace Silmaril.MLIRSSA.Ordered.Loops

open Silmaril.SSA.RVSDG (Dialect)

variable {V : Type} {D : Dialect.{0,0} V PUnit} {a : Row V} {X Y : Type}

/-- Recover exactly the body outcome underlying a loop transition. -/
def unturn (M : Model D) : Result M a ⊕ Carry M a → Result M (.control 2 :: a)
  | .inl (.inl e) => .inl e
  | .inl (.inr (xs, s)) => .inr (.cons ⟨0⟩ xs, s)
  | .inr (xs, s) => .inr (.cons ⟨1⟩ xs, s)

/-- An actual, completed activation that chose to restart. -/
def backedge (f : X → Set (Y ⊕ X)) (x x' : X) : Prop := Sum.inr x' ∈ f x

/-- At most this many body activations. The right alternative keeps the
current configuration for resumption, including at budget zero. -/
def drive (f : X → Y ⊕ X) : Nat → X → Y ⊕ X
  | 0, x => .inr x
  | n + 1, x => (f x).elim Sum.inl (drive f n)

/-- Execute one acyclic activation with the original fallible runner. -/
def tick (M : Ordered.Model D) (body : Ordered.Block D [a] (.control 2 :: a)) :
    Carry (deterministic M) a → Result (deterministic M) a ⊕ Carry (deterministic M) a :=
  fun p => turn (deterministic M) (encode (Ordered.run M body (p.1, .unit) p.2))

end Silmaril.MLIRSSA.Ordered.Loops
