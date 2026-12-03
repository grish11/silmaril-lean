module

public import Silmaril.Computability.CounterMachine.Two.Thms

/-!
# Two-counter arithmetic macros

Reusable program fragments for a two-counter machine
(`Silmaril.Computability.CounterMachine.Two`), with exact contracts: entry state,
exact instruction count, exit state, and both counter contents at the exit — so the
scratch counter's restoration is part of every statement.

A fragment is described by a *layout*: the states it occupies in a host machine,
together with what the host's table does at those states. A layout's loop states are
pinned by table equations, while a push chain is pinned by a run contract
(`push_spec`), so any concrete chain of states realizing it will do. The contracts in
`Thms` then hold for every host machine carrying the layout, and the concrete machines
below are instances rather than special cases.

## The macros

* `DrainA m d` empties counter `a`, adding `d` to counter `b` per unit removed:
  `(a, b) ↦ (0, b + d * a)`.
* `DrainB m d` is its mirror image, `(a, b) ↦ (a + d * b, 0)`. The mirror is proved by
  the counter swap below rather than by a second induction.
* `Mul m k` is `DrainA m k` followed by `DrainB m 1`: `(a, 0) ↦ (k * a, 0)`, which is
  multiplication by the fixed constant `k` with `b` as the only scratch counter.
* `DivMod m d` divides counter `a` by a fixed positive `d`, leaving the quotient in `b`
  and the remainder *in the control state*: `(a, b) ↦ (0, b + a / d)` at the exit state
  `stop (a % d)`. A counter machine cannot store the remainder in a counter it is also
  using, and the finite control has room for it, which is what makes the Minsky
  division argument work.

## Counter swap

`swapMachine` exchanges the two counters' roles. It commutes with `step`
(`Thms.step_swapMachine`), so it is an instance of the simulation transfer proved in
`CounterMachine.Thms`, and every mirrored contract follows from its unmirrored form.
-/

@[expose] public section

namespace Silmaril.Computability.CounterMachine.Two.Macros

/-! ## Exchanging the two counters -/

/-- Exchange the roles of the two counters in an instruction. -/
def swapInstruction {Q : Type} : Instruction Q → Instruction Q
  | .incA target => .incB target
  | .incB target => .incA target
  | .decAOrJump positive zero => .decBOrJump positive zero
  | .decBOrJump positive zero => .decAOrJump positive zero
  | .halt => .halt

/-- Exchange the roles of the two counters in a machine. -/
def swapMachine {Q : Type} (m : Machine Q) : Machine Q where
  start := m.start
  transition q := swapInstruction (m.transition q)

/-- Exchange the two counter contents of a configuration. -/
def swapConfig {Q : Type} (c : Config Q) : Config Q := ⟨c.state, c.b, c.a⟩

/-! ## Layouts -/

/-- A fragment that empties counter `a`, adding `d` to counter `b` for every unit
removed. `loop` tests and decrements `a`; `push` is any chain that adds `d` to `b` in
exactly `d` instructions and returns to `loop`; `exit` is where the fragment leaves,
with `a` empty. -/
structure DrainA {Q : Type} (m : Machine Q) (d : Nat) where
  /-- Entry: test and decrement counter `a`. -/
  loop : Q
  /-- Entry of the chain that adds `d` to counter `b`. -/
  push : Q
  /-- Where the fragment leaves, with counter `a` empty. -/
  exit : Q
  /-- The loop branches to the push chain while `a` is positive. -/
  loop_spec : m.transition loop = .decAOrJump push exit
  /-- The push chain adds exactly `d` to counter `b` in exactly `d` instructions. -/
  push_spec : ∀ a b, m.runFrom d ⟨push, a, b⟩ = some ⟨loop, a, b + d⟩

/-- The mirror image of `DrainA`: empties counter `b`, adding `d` to counter `a` for
every unit removed. -/
structure DrainB {Q : Type} (m : Machine Q) (d : Nat) where
  /-- Entry: test and decrement counter `b`. -/
  loop : Q
  /-- Entry of the chain that adds `d` to counter `a`. -/
  push : Q
  /-- Where the fragment leaves, with counter `b` empty. -/
  exit : Q
  /-- The loop branches to the push chain while `b` is positive. -/
  loop_spec : m.transition loop = .decBOrJump push exit
  /-- The push chain adds exactly `d` to counter `a` in exactly `d` instructions. -/
  push_spec : ∀ a b, m.runFrom d ⟨push, a, b⟩ = some ⟨loop, a + d, b⟩

/-- Multiplication of counter `a` by the fixed constant `k`, with counter `b` as the
only scratch: drain `a` into `b` at `k` per unit, then move `b` back into `a`. -/
structure Mul {Q : Type} (m : Machine Q) (k : Nat) where
  /-- The first phase: `(a, b) ↦ (0, b + k * a)`. -/
  drain : DrainA m k
  /-- The second phase: `(0, c) ↦ (c, 0)`. -/
  move : DrainB m 1
  /-- The phases are wired in sequence. -/
  link : drain.exit = move.loop

/-- Division of counter `a` by a fixed positive `d`, with counter `b` collecting the
quotient and the control state recording the remainder.

`test r` has already removed `r` of the `d` units of the current round. Removing the
last one reaches `tick`, which adds one to the quotient and starts the next round.
Running out of units at `test r` leaves the fragment at `stop r`, so the exit state
names the remainder. Only the states `test r` and `stop r` with `r < d` are used. -/
structure DivMod {Q : Type} (m : Machine Q) (d : Nat) where
  /-- Round state: `r` units of this round have been removed from counter `a`. -/
  test : Nat → Q
  /-- Adds one to the quotient in counter `b` and starts the next round. -/
  tick : Q
  /-- Exit states, one per remainder. -/
  stop : Nat → Q
  /-- A round with units left to remove continues to the next round state. -/
  test_spec : ∀ r, r + 1 < d → m.transition (test r) = .decAOrJump (test (r + 1)) (stop r)
  /-- Removing the last unit of a round reaches `tick`. -/
  test_last : ∀ r, r + 1 = d → m.transition (test r) = .decAOrJump tick (stop r)
  /-- `tick` counts the completed round and starts the next one. -/
  tick_spec : m.transition tick = .incB (test 0)

/-! ## Costs

Each macro's instruction count, as an explicit function of its input. These are exact:
the contracts in `Thms` are equations on `runFrom` at precisely these counts. -/

/-- Instructions used by `DrainA m d` on `(a, b)`: one test and `d` pushes per unit of
`a`, then the test that finds `a` empty. -/
def drainCost (d a : Nat) : Nat := a * (d + 1) + 1

/-- Instructions used by `Mul m k` on `(a, b)`: the drain, then the move of
`b + k * a` units back into `a`. -/
def mulCost (k a b : Nat) : Nat := drainCost k a + drainCost 1 (b + k * a)

/-- Instructions used by `DivMod m d` on `a`: a test per unit removed plus one `tick`
per completed round, then the round that runs out. -/
def divModCost (d a : Nat) : Nat := a / d * (d + 1) + a % d + 1

/-! ## Concrete machines

Standalone instances of the layouts above, so the macros are executable and their step
counts can be checked by running them. -/

/-- Control states of `mulMachine n`, which multiplies counter `a` by `n + 1` with
counter `b` as scratch: drain `a` into `b` at `n + 1` per unit, then move `b` back.
`push i` still owes `i + 1` increments of counter `b`. -/
inductive MulQ (n : Nat) where
  /-- Test and decrement counter `a`. -/
  | drain
  /-- Owes `remaining + 1` more increments of counter `b`. -/
  | push (remaining : Fin (n + 1))
  /-- Test and decrement counter `b`. -/
  | move
  /-- Add one to counter `a`. -/
  | bump
  /-- Both phases are finished. -/
  | done
  deriving DecidableEq, Repr

/-- The standalone multiply-by-`n + 1` machine. Its first phase on its own is the
drain macro, and the two phases together are the multiplication macro. -/
def mulMachine (n : Nat) : Machine (MulQ n) where
  start := .drain
  transition := fun
    | .drain => .decAOrJump (.push (Fin.last n)) .move
    | .push i =>
      .incB (if i.val = 0 then .drain else .push ⟨i.val - 1, by have := i.isLt; omega⟩)
    | .move => .decBOrJump .bump .done
    | .bump => .incA .move
    | .done => .halt

/-- Control states of `divModMachine n`, which divides counter `a` by `n + 1`. -/
inductive DivQ (n : Nat) where
  /-- `taken` units of the current round have been removed from counter `a`. -/
  | test (taken : Fin (n + 1))
  /-- Count the completed round in counter `b`. -/
  | tick
  /-- Counter `a` ran out with remainder `rem`. -/
  | stop (rem : Fin (n + 1))
  deriving DecidableEq, Repr

/-- The standalone division machine for the divisor `n + 1`. -/
def divModMachine (n : Nat) : Machine (DivQ n) where
  start := .test 0
  transition := fun
    | .test i =>
      .decAOrJump
        (if h : i.val + 1 = n + 1 then .tick else .test ⟨i.val + 1, by omega⟩)
        (.stop i)
    | .tick => .incB (.test 0)
    | .stop _ => .halt

/-- The index of a layout state in a concrete machine: `r` itself while `r < n + 1`. -/
def index (n r : Nat) : Fin (n + 1) := ⟨r % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

end Silmaril.Computability.CounterMachine.Two.Macros
