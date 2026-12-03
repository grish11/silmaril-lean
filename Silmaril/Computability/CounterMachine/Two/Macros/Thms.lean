module

public import Silmaril.Computability.CounterMachine.Two.Macros.Defs
import Silmaril.Proofs.Computability.CounterMachine.Two.Macros.Instances

/-!
# Contracts of the two-counter arithmetic macros

Every contract is an equation on `runFrom` at an exact instruction count, so each one
states the entry configuration, termination with its exact cost, the exit state, and
both counter contents at the exit — the scratch counter's restoration included.

The contracts hold for any host machine carrying the layout. `mulMachine` and
`divModMachine` are instances, which makes the macros executable; see `Examples`.
-/

public section

namespace Silmaril.Computability.CounterMachine.Two.Macros

open Silmaril.Proofs.Computability.CounterMachine.Two.Macros

variable {Q : Type} {m : Machine Q} {d : Nat}

/-! ## Chaining exact runs -/

theorem runFrom_one (c : Config Q) : m.runFrom 1 c = m.step c :=
  Proofs.Computability.CounterMachine.Two.Macros.runFrom_one c

/-- Exact runs compose, and their instruction counts add. This is how the macros are
sequenced. -/
theorem runFrom_trans {i j : Nat} {source middle final : Config Q}
    (first : m.runFrom i source = some middle)
    (second : m.runFrom j middle = some final) :
    m.runFrom (i + j) source = some final :=
  Proofs.Computability.CounterMachine.Two.Macros.runFrom_trans first second

/-! ## Exchanging the two counters

The swap is a behaviour-preserving involution on two-counter machines: it commutes with
`step`, so it is an instance of the simulation transfer of `CounterMachine.Thms`. Every
mirrored macro is derived from its unmirrored form this way rather than proved twice. -/

theorem step_swapMachine (m : Machine Q) (c : Config Q) :
    (swapMachine m).step (swapConfig c) = (m.step c).map swapConfig :=
  Proofs.Computability.CounterMachine.Two.Macros.step_swapMachine m c

theorem runFrom_swapMachine (m : Machine Q) (n : Nat) (c : Config Q) :
    (swapMachine m).runFrom n (swapConfig c) = (m.runFrom n c).map swapConfig :=
  Proofs.Computability.CounterMachine.Two.Macros.runFrom_swapMachine m n c

theorem runFrom_swap {n : Nat} {entry exit : Q} {a b a' b' : Nat}
    (h : m.runFrom n ⟨entry, a, b⟩ = some ⟨exit, a', b'⟩) :
    (swapMachine m).runFrom n ⟨entry, b, a⟩ = some ⟨exit, b', a'⟩ :=
  Proofs.Computability.CounterMachine.Two.Macros.runFrom_swap h

theorem runFrom_of_swap {n : Nat} {entry exit : Q} {a b a' b' : Nat}
    (h : (swapMachine m).runFrom n ⟨entry, b, a⟩ = some ⟨exit, b', a'⟩) :
    m.runFrom n ⟨entry, a, b⟩ = some ⟨exit, a', b'⟩ :=
  Proofs.Computability.CounterMachine.Two.Macros.runFrom_of_swap h

/-! ## Draining a counter

Entry: the loop state with any counter contents. Exit: the fragment's exit state with
the drained counter empty and `d` per drained unit added to the other. Termination:
exactly `drainCost d` instructions, one test per unit plus `d` pushes, plus the test
that finds the counter empty. -/

theorem drainA_runs (l : DrainA m d) (a b : Nat) :
    m.runFrom (drainCost d a) ⟨l.loop, a, b⟩ = some ⟨l.exit, 0, b + d * a⟩ :=
  Proofs.Computability.CounterMachine.Two.Macros.drainA_runs l a b

theorem drainB_runs (l : DrainB m d) (a b : Nat) :
    m.runFrom (drainCost d b) ⟨l.loop, a, b⟩ = some ⟨l.exit, a + d * b, 0⟩ :=
  Proofs.Computability.CounterMachine.Two.Macros.drainB_runs l a b

/-! ## Multiplication by a fixed constant -/

/-- Multiply-accumulate: counter `a` is multiplied by `k` and added to whatever counter
`b` held, and the scratch counter is left empty. -/
theorem mul_runs {k : Nat} (l : Mul m k) (a b : Nat) :
    m.runFrom (mulCost k a b) ⟨l.drain.loop, a, b⟩ = some ⟨l.move.exit, b + k * a, 0⟩ :=
  Proofs.Computability.CounterMachine.Two.Macros.mul_runs l a b

/-- Entered with an empty scratch counter, the macro is multiplication by the fixed
constant `k`: `(a, 0) ↦ (k * a, 0)`, in exactly `mulCost k a 0` instructions. -/
theorem mul_runs_of_empty {k : Nat} (l : Mul m k) (a : Nat) :
    m.runFrom (mulCost k a 0) ⟨l.drain.loop, a, 0⟩ = some ⟨l.move.exit, k * a, 0⟩ :=
  Proofs.Computability.CounterMachine.Two.Macros.mul_runs_of_empty l a

/-! ## Division with remainder

Entry: the round state `test 0`. Exit: `stop (a % d)` — the remainder is in the control
state, which is the only place a machine using both counters can keep it. The quotient
joins counter `b`, counter `a` is left empty, and the cost is exactly `divModCost d a`.
-/

/-- A round that runs out of units stops with the remainder it reached. -/
theorem divMod_round_stop (l : DivMod m d) (a r b : Nat) (h : r + a < d) :
    m.runFrom (a + 1) ⟨l.test r, a, b⟩ = some ⟨l.stop (r + a), 0, b⟩ :=
  Proofs.Computability.CounterMachine.Two.Macros.divMod_round_stop l a r b h

/-- A round that completes reaches `tick`, having removed its `d` units. -/
theorem divMod_round_tick (l : DivMod m d) (g r a b : Nat)
    (hsum : g + r = d) (hpos : 0 < g) (hle : g ≤ a) :
    m.runFrom g ⟨l.test r, a, b⟩ = some ⟨l.tick, a - g, b⟩ :=
  Proofs.Computability.CounterMachine.Two.Macros.divMod_round_tick l g r a b hsum hpos hle

theorem divMod_runs (l : DivMod m d) (hd : 0 < d) (a b : Nat) :
    m.runFrom (divModCost d a) ⟨l.test 0, a, b⟩
      = some ⟨l.stop (a % d), 0, b + a / d⟩ :=
  Proofs.Computability.CounterMachine.Two.Macros.divMod_runs l hd a b

/-! ## The concrete machines are instances -/

/-- The first phase of `mulMachine n` is the drain macro for the constant `n + 1`. -/
def drainLayout (n : Nat) : DrainA (mulMachine n) (n + 1) :=
  Proofs.Computability.CounterMachine.Two.Macros.drainLayout n

/-- The second phase of `mulMachine n` moves counter `b` back into counter `a`. -/
def moveLayout (n : Nat) : DrainB (mulMachine n) 1 :=
  Proofs.Computability.CounterMachine.Two.Macros.moveLayout n

/-- `mulMachine n` carries the multiplication macro for the constant `n + 1`. -/
def mulLayout (n : Nat) : Mul (mulMachine n) (n + 1) :=
  Proofs.Computability.CounterMachine.Two.Macros.mulLayout n

/-- `divModMachine n` carries the division macro for the divisor `n + 1`. -/
def divModLayout (n : Nat) : DivMod (divModMachine n) (n + 1) :=
  Proofs.Computability.CounterMachine.Two.Macros.divModLayout n

theorem mulMachine_drain_runs (n a b : Nat) :
    (mulMachine n).runFrom (drainCost (n + 1) a) ⟨.drain, a, b⟩
      = some ⟨.move, 0, b + (n + 1) * a⟩ :=
  Proofs.Computability.CounterMachine.Two.Macros.mulMachine_drain_runs n a b

/-- The executable multiplication: `mulMachine n` takes `(a, 0)` to `((n + 1) * a, 0)`
in exactly `mulCost (n + 1) a 0` instructions. -/
theorem mulMachine_runs (n a : Nat) :
    (mulMachine n).runFrom (mulCost (n + 1) a 0) ⟨.drain, a, 0⟩
      = some ⟨.done, (n + 1) * a, 0⟩ :=
  Proofs.Computability.CounterMachine.Two.Macros.mulMachine_runs n a

/-- The executable division: `divModMachine n` takes `(a, b)` to `(0, b + a / (n + 1))`
and halts in the state naming `a % (n + 1)`. -/
theorem divModMachine_runs (n a b : Nat) :
    (divModMachine n).runFrom (divModCost (n + 1) a) ⟨.test (index n 0), a, b⟩
      = some ⟨.stop (index n (a % (n + 1))), 0, b + a / (n + 1)⟩ :=
  Proofs.Computability.CounterMachine.Two.Macros.divModMachine_runs n a b

end Silmaril.Computability.CounterMachine.Two.Macros
