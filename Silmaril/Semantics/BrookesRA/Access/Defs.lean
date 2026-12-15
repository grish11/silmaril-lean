module

public import Silmaril.Semantics.BrookesRA.Ground.Thms

/-! Single-thread memory premises of Figs. 9–10. -/

@[expose] public section
noncomputable section

namespace Silmaril.Semantics.BrookesRA

open Classical
variable {L V : Type}

structure Release (a : View L) (μ : Memory L V) (n : Message L V) : Prop where
  valid : n.valid
  later : a n.loc < n.time
  carries : n.view = Function.update a n.loc n.time
  free : ∀ e ∈ μ, n.apart e

/-- The optional silent advancement takes the same view step as a read. -/
def advance (a : View L) (μ : Memory L V) (b : View L) : Prop :=
  ∃ n ∈ μ, a n.loc ≤ n.time ∧ b = join a n.view

end Silmaril.Semantics.BrookesRA
