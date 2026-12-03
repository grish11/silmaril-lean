module

public import Silmaril.Computability.CounterMachine.Two.Macros.Thms
public meta import Silmaril.Computability.CounterMachine.Two.Defs
public meta import Silmaril.Computability.CounterMachine.Two.Macros.Defs

/-!
# Running the two-counter arithmetic macros

The contracts of `Thms` are equations at exact instruction counts, so they can be
checked by running the machines: each `#guard` below compares a real run against the
cost formula and the configuration the contract predicts.
-/

@[expose] public section

namespace Silmaril.Computability.CounterMachine.Two.Macros.Examples

/-! ## Multiplication by three -/

-- The drain phase alone: 4 units of `a` become 12 units of `b` in `drainCost 3 4 = 17`
-- instructions.
#guard (mulMachine 2).runFrom (drainCost 3 4) ⟨.drain, 4, 0⟩ == some ⟨.move, 0, 12⟩
#guard drainCost 3 4 == 17

-- Both phases: `(4, 0) ↦ (12, 0)` in `mulCost 3 4 0 = 42` instructions, and the halt
-- is the next one.
#guard mulCost 3 4 0 == 42
#guard (mulMachine 2).run 4 0 (mulCost 3 4 0) == some ⟨.done, 12, 0⟩
#guard (mulMachine 2).haltWithin 4 0 100 == some 43
#guard (mulMachine 2).haltWithin 4 0 42 == none

-- The cost formula is exact on a range of inputs, and so is the product.
#guard [0, 1, 2, 3, 5, 9].all fun a =>
  (mulMachine 2).haltWithin a 0 2000 == some (mulCost 3 a 0 + 1)
#guard [0, 1, 2, 3, 5, 9].all fun a =>
  (mulMachine 2).run a 0 (mulCost 3 a 0) == some ⟨.done, 3 * a, 0⟩

-- Multiplication by one and by five, from the same construction.
#guard [0, 1, 4, 7].all fun a =>
  (mulMachine 0).run a 0 (mulCost 1 a 0) == some ⟨.done, a, 0⟩
#guard [0, 1, 4, 7].all fun a =>
  (mulMachine 4).run a 0 (mulCost 5 a 0) == some ⟨.done, 5 * a, 0⟩

-- Multiply-accumulate: a nonempty scratch counter is added to the product.
#guard (mulMachine 2).runFrom (mulCost 3 4 6) ⟨.drain, 4, 6⟩ == some ⟨.done, 18, 0⟩

/-- The proved contract, specialized and evaluated. -/
example : (mulMachine 2).runFrom (mulCost 3 4 0) ⟨.drain, 4, 0⟩ = some ⟨.done, 12, 0⟩ := by
  simpa using mulMachine_runs 2 4

/-! ## Division by three with remainder -/

-- `14 = 4 * 3 + 2`: the quotient lands in counter `b` and the halting state names the
-- remainder, in `divModCost 3 14 = 19` instructions.
#guard divModCost 3 14 == 19
#guard (divModMachine 2).run 14 0 (divModCost 3 14) == some ⟨.stop 2, 0, 4⟩
#guard (divModMachine 2).haltWithin 14 0 100 == some 20
#guard (divModMachine 2).haltWithin 14 0 19 == none

-- Exact cost and exact quotient-remainder split on a range of inputs.
#guard [0, 1, 2, 3, 4, 9, 14, 20].all fun a =>
  (divModMachine 2).haltWithin a 0 2000 == some (divModCost 3 a + 1)
#guard [0, 1, 2, 3, 4, 9, 14, 20].all fun a =>
  (divModMachine 2).run a 0 (divModCost 3 a) == some ⟨.stop (index 2 (a % 3)), 0, a / 3⟩

-- Division by one leaves no remainder, and division by five keeps four of them apart.
#guard [0, 3, 7].all fun a =>
  (divModMachine 0).run a 0 (divModCost 1 a) == some ⟨.stop 0, 0, a⟩
#guard [0, 1, 4, 5, 13].all fun a =>
  (divModMachine 4).run a 0 (divModCost 5 a) == some ⟨.stop (index 4 (a % 5)), 0, a / 5⟩

-- The quotient is added to whatever counter `b` already held.
#guard (divModMachine 2).runFrom (divModCost 3 14) ⟨.test 0, 14, 10⟩
  == some ⟨.stop 2, 0, 14⟩

/-- The proved contract, specialized and evaluated. -/
example : (divModMachine 2).runFrom (divModCost 3 14) ⟨.test 0, 14, 0⟩
    = some ⟨.stop 2, 0, 4⟩ := by
  have hentry : index 2 0 = 0 := by decide
  have hstop : index 2 2 = 2 := by decide
  simpa [hentry, hstop] using divModMachine_runs 2 14 0

/-! ## The counter swap

The swapped machine runs the mirrored macro: the first phase of `mulMachine 2` drains
counter `b` into counter `a` instead. -/

#guard (swapMachine (mulMachine 2)).runFrom (drainCost 3 4) ⟨.drain, 0, 4⟩
  == some ⟨.move, 12, 0⟩

/-- The mirror is the swap of the proved drain contract, not a second development. -/
example : (swapMachine (mulMachine 2)).runFrom (drainCost 3 4) ⟨.drain, 0, 4⟩
    = some ⟨.move, 12, 0⟩ := by
  have h := runFrom_swap (mulMachine_drain_runs 2 4 0)
  simpa using h

end Silmaril.Computability.CounterMachine.Two.Macros.Examples
