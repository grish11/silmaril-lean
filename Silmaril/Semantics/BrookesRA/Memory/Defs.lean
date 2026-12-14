module

public import Mathlib.Algebra.Order.Ring.Unbundled.Rat
public import Mathlib.Data.Finset.Insert
public import Mathlib.Logic.Relation

/-! Rational views and interval messages of Dvir, Kammar and Lahav,
[TOPLAS 2025](https://doi.org/10.1145/3715096), §§5–6. -/

@[expose] public section

namespace Silmaril.Semantics.BrookesRA

abbrev View (L : Type) := L → ℚ

/-- The end of the half-open interval is carried in the release view. -/
structure Message (L V : Type) where
  loc : L
  val : V
  start : ℚ
  view : View L

abbrev Memory (L V : Type) := Finset (Message L V)

variable {L V : Type}

def Message.time (n : Message L V) : ℚ := n.view n.loc

def Message.valid (n : Message L V) : Prop := n.start < n.time

def Message.apart (n e : Message L V) : Prop :=
  n.loc ≠ e.loc ∨ n.time ≤ e.start ∨ e.time ≤ n.start

def points (a : View L) (n : Message L V) : Prop := a n.loc = n.time

def down (a : View L) (μ : Memory L V) : Prop :=
  ∀ l, ∃ n ∈ μ, n.loc = l ∧ points a n ∧ n.view ≤ a

/-- Edges of the points-to graph exclude the diagonal. -/
def edge (μ : Memory L V) (n e : Message L V) : Prop :=
  n ∈ μ ∧ e ∈ μ ∧ n ≠ e ∧ points n.view e

def minimal (μ : Memory L V) (n : Message L V) : Prop :=
  ∀ e ∈ μ, e.loc = n.loc → n.time ≤ e.time

structure WellFormed (μ : Memory L V) : Prop where
  nonempty : μ.Nonempty
  valid : ∀ n ∈ μ, n.valid
  scattered : ∀ n ∈ μ, ∀ e ∈ μ, n ≠ e → n.apart e
  causal : ∀ n ∈ μ, down n.view μ
  cycles : ∀ n, Relation.TransGen (edge μ) n n → minimal μ n

/-- All locations are represented exactly once with a common initial view.
The initial timestamps and stored values need not be zero. -/
structure Initial (a : View L) (μ : Memory L V) : Prop where
  nonempty : μ.Nonempty
  valid : ∀ n ∈ μ, n.valid
  shared : ∀ n ∈ μ, n.view = a
  unique : ∀ l, ∃! n, n ∈ μ ∧ n.loc = l

def join (a b : View L) : View L := fun l => max (a l) (b l)

/-- §7.2 takes the greatest lower bound *among* downward-pointing views
of the opening memory. Pointwise minimum fails in Example 7.3. -/
def infAt (μ : Memory L V) (a b c : View L) : Prop :=
  down c μ ∧ c ≤ a ∧ c ≤ b ∧ ∀ d, down d μ → d ≤ a → d ≤ b → d ≤ c

end Silmaril.Semantics.BrookesRA
