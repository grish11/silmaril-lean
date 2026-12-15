module

public import Silmaril.Semantics.BrookesRA.Access.Thms

/-! The parallel clause of Dvir, Kammar and Lahav,
[TOPLAS 2025](https://doi.org/10.1145/3715096), Proposition 7.5, reads
`P₁ |||ᴺ P₂ = P₁ |||ᴳ P₂` for `Pᵢ ∈ G Xᵢ` and `f : X₁ → G X₂`.
Only the bind clause uses `f`. See the [author manuscript](https://www.cs.tau.ac.il/~orilahav/papers/toplas25.pdf#page=30),
pp. 28–31, for the carrier, the opening-memory infimum and Loosen.
The PDF has SHA-256
`1cfc393c4c84ca12db26f70986e8c8d65115089255b02686b9c3643cf470280f`.

This regression compares the two Lean forks on identical input trace sets.
It concerns membership of a two-transition trace from a well-formed memory.
It makes no claim about evaluation from initial states or contextual adequacy.

Run `make check CHECK_TARGETS=+Silmaril.Semantics.BrookesRA.ForkClosure.Tests`. -/

@[expose] public section
noncomputable section

namespace Silmaril.Semantics.BrookesRA.ForkClosure

open Classical
variable {L V X : Type}

/-- Forget only the generating closure requirement. -/
def asNull (P : Behavior L V .generating X) : Behavior L V .null X where
  accepts := P.accepts
  valid := P.valid
  stable _ r _ := False.elim r
  small := P.small

/-- Coordinates are x (false) and y (true). -/
def xy (x y : ℚ) : View Bool := fun l => if l then y else x

def x0 : Message Bool UInt8 := ⟨false, 0, -1, xy 0 0⟩
def y0 : Message Bool UInt8 := ⟨true,  0, -1, xy 0 0⟩
def y1 : Message Bool UInt8 := ⟨true,  0,  0, xy 0 1⟩
def x2 : Message Bool UInt8 := ⟨false, 1,  1, xy 2 0⟩
def x1 : Message Bool UInt8 := ⟨false, 1,  0, xy 1 1⟩
def x1Weak : Message Bool UInt8 := { x1 with view := xy 1 0 }

def initialMem : Memory Bool UInt8 := {x0, y0}
def base : Memory Bool UInt8 := insert y1 (insert x2 initialMem)
def strongMem : Memory Bool UInt8 := insert x1 base
def weakMem : Memory Bool UInt8 := insert x1Weak base

/-- The two idle transitions have no local messages and no memory gap. -/
def forkFrame (μ : Memory Bool UInt8) : Frame Bool UInt8 :=
  ⟨xy 0 0, [(μ, μ), (μ, μ)], xy 2 1⟩

/-- Generating closure of just two idle traces, both returning `x`. -/
def operand (x : X) : Behavior Bool UInt8 .generating X :=
  generate (fun t r => r = x ∧ (t = idle (xy 1 1) strongMem ∨ t = idle (xy 2 0) strongMem))
    (Set.countable_singleton x) (fun _ _ h => h.1)

end Silmaril.Semantics.BrookesRA.ForkClosure
