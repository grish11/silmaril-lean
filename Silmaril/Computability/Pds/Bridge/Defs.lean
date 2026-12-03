module

public import Silmaril.Computability.Pds.Saturation.Thms

/-!
# The decision bridge: a fixed word, an alternating pushdown automaton, a decision

This module closes the chain
[alternating pushdown automaton](../../Pushdown/Alternating/Defs.lean) → [alternating
pushdown system](../Defs.lean) → [saturation](../Saturation/Defs.lean) → a `Bool`. The
reduction of #7466 turns full-input acceptance of **one fixed word** into a reachability
query; this module compiles that query's target set into a target automaton and hands the
pair to the solver, so that `Thms` can state an `iff` between a computation and
`Alternating.Machine.AcceptsWith`.

## Why the solver had to be relativized

The reduction's target set is

```
target m w accept c = accept ⟨c.location.1, w.drop c.location.2, c.stack⟩
                        ∨ (⟨c.location.1, []⟩ ∈ m.universal)
```

and it is **unbounded in the control locations**: the first disjunct holds at *every*
position above `w.length`, and the second holds at every position and every stack. No
automaton built from finite data denotes that set globally. So the bridge uses the
relativized solver (`Saturation.reaches_iff_acceptsCheck_dom`), which asks for the
denotation only at the roots the construction can look at. Those roots are exactly
`solverStates m w`, and the relativization predicate is membership in that list — the same
statement the solver's covering hypotheses already need, so nothing extra is assumed.

## The target automaton

`targetAutomatonOf letters nilRoots anyRoots` has one auxiliary state `Sum.inr ()`, the
**accept-all** state: an edge `⊤ --γ--> {⊤}` for each `γ ∈ letters` and `⊤ ∈ final`, so it
accepts every word over `letters` (`Thms.accepts_inr`). Then

* a root in `nilRoots` is final and has no outgoing edge, so it accepts exactly the empty
  stack;
* a root in `anyRoots` is final and has an edge `--γ--> {⊤}` for each letter, so it accepts
  every stack.

Every obligation is `Sum.inr ()`, so the automaton satisfies `NoRootTargets`
(`Thms.noRootTargets_targetAutomatonOf`) — it has no edge into a control root, which is the
standard requirement and what the solver's soundness needs. The edge list is `dedup`ed, so
it is nodup by construction.

## The three full-input acceptance modes

All three are instances of the same pair of root lists, differing only in which roots accept
the empty stack and which accept any stack. In every case the **empty universal group**
disjunct contributes `vacuousRoots`, which accept any stack, because that disjunct
constrains neither the position nor the stack.

| mode | `nilRoots` | `anyRoots` |
| --- | --- | --- |
| `Config.EmptyStack` | every control state at position `w.length` | `vacuousRoots` |
| `Config.FinalState F` | none | accepting states at `w.length`, and `vacuousRoots` |
| `Config.FinalStateEmptyStack F` | accepting states at `w.length` | `vacuousRoots` |

The letters must **cover** the stack alphabet (`∀ γ, γ ∈ letters`): the accept-all state
can only accept words over the letters it has edges for, while the target set puts no
restriction on the stack. That is the finite-alphabet restriction the bridge is stated
under, and it is the usual one — a pushdown automaton has a finite stack alphabet.

## Running it

`saturate` iterates a fixed number of rounds, and the round bound of
`Saturation.satClosed_saturate_of_le` is astronomically large, so `decide` cannot evaluate
it. `Thms` therefore offers two forms: one taking `hstable`, a check that one more round
adds nothing — decidable, so `decide` discharges it for a concrete machine — and one taking
the round bound, for the statement that does not mention a witness.

**No runtime claim.** See
[docs/projects/apda-decision-bridge.md](../../../../docs/projects/apda-decision-bridge.md):
`leadSets` and `List.sections` materialize a recursive Cartesian product of obligation lists
with many duplicates, and nothing here is a cost model.
-/

@[expose] public section

namespace Silmaril.Computability.Pds.Bridge

open Silmaril.Computability.Pushdown
open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Saturation

/-! The bridge is stated for `Type`-valued state, input and stack types: the solver puts the
control locations and the auxiliary states of the automaton in one universe, and every
concrete machine is of this shape. -/

variable {Q T Γ : Type}

/-! ## The states the solver ranges over -/

/-- The solver's states: the auxiliary accept-all state, and every root pairing a control
state the machine can be in with a position within the word. Membership in this list is the
relativization predicate the bridge uses. -/
def solverStates (m : Alternating.Machine Q T Γ) (w : List T) :
    List ((Q × Nat) ⊕ Unit) :=
  Sum.inr () :: m.controlStates.flatMap fun q =>
    (List.range (w.length + 1)).map fun i => Sum.inl (q, i)

/-! ## The root lists of the three modes -/

section Roots

variable [DecidableEq Q] [DecidableEq T] [DecidableEq Γ]

/-- The roots at which an empty universal group makes acceptance vacuous, at every position
within the word. -/
def vacuousRoots (m : Alternating.Machine Q T Γ) (w : List T) : List (Q × Nat) :=
  (m.controlStates.filter fun q =>
      (⟨q, []⟩ : Alternating.Universal Q T Γ) ∈ m.universal).flatMap fun q =>
    (List.range (w.length + 1)).map fun i => (q, i)

/-- Every control state, at the position past the last letter. -/
def endRoots (m : Alternating.Machine Q T Γ) (w : List T) : List (Q × Nat) :=
  m.controlStates.map fun q => (q, w.length)

/-- The accepting control states, at the position past the last letter. -/
def endRootsIn (m : Alternating.Machine Q T Γ) (w : List T) (F : List Q) :
    List (Q × Nat) :=
  (m.controlStates.filter fun q => q ∈ F).map fun q => (q, w.length)

/-! ## The target automaton -/

/-- The target automaton of a pair of root lists: one auxiliary accept-all state, the roots
of `nilRoots` accepting exactly the empty stack, and the roots of `anyRoots` accepting every
stack over `letters`. Every obligation is the auxiliary state, so no edge leads into a
root. -/
def targetAutomatonOf (letters : List Γ) (nilRoots anyRoots : List (Q × Nat)) :
    Automaton ((Q × Nat) ⊕ Unit) Γ :=
  { edges :=
      ((letters.map fun γ =>
          (⟨Sum.inr (), γ, [Sum.inr ()]⟩ : Edge ((Q × Nat) ⊕ Unit) Γ)) ++
        anyRoots.flatMap fun r =>
          letters.map fun γ =>
            (⟨Sum.inl r, γ, [Sum.inr ()]⟩ : Edge ((Q × Nat) ⊕ Unit) Γ)).dedup
    final := Sum.inr () :: (nilRoots ++ anyRoots).map Sum.inl }

/-- The target automaton for acceptance by empty stack. -/
def targetEmptyStack (m : Alternating.Machine Q T Γ) (w : List T) (letters : List Γ) :
    Automaton ((Q × Nat) ⊕ Unit) Γ :=
  targetAutomatonOf letters (endRoots m w) (vacuousRoots m w)

/-- The target automaton for acceptance by final state. -/
def targetFinalState (m : Alternating.Machine Q T Γ) (w : List T) (letters : List Γ)
    (F : List Q) : Automaton ((Q × Nat) ⊕ Unit) Γ :=
  targetAutomatonOf letters [] (endRootsIn m w F ++ vacuousRoots m w)

/-- The target automaton for acceptance by final state and empty stack. -/
def targetFinalStateEmptyStack (m : Alternating.Machine Q T Γ) (w : List T)
    (letters : List Γ) (F : List Q) : Automaton ((Q × Nat) ⊕ Unit) Γ :=
  targetAutomatonOf letters (endRootsIn m w F) (vacuousRoots m w)

/-! ## The decision -/

/-- The saturated automaton of the reduction at a target automaton, after `n` rounds. -/
def solve (m : Alternating.Machine Q T Γ) (w : List T)
    (A₀ : Automaton ((Q × Nat) ⊕ Unit) Γ) (n : Nat) :
    Automaton ((Q × Nat) ⊕ Unit) Γ :=
  saturate (solverStates m w) (ofMachine m w) A₀ n

/-- The decision: does the machine accept `w`, with the acceptance condition the target
automaton describes? -/
def decideAccepts (m : Alternating.Machine Q T Γ) (w : List T)
    (A₀ : Automaton ((Q × Nat) ⊕ Unit) Γ) (n : Nat) : Bool :=
  acceptsCheck (solve m w A₀ n) (Sum.inl (m.start, 0)) m.initialStack

/-- The decision for acceptance by empty stack. -/
def decideEmptyStack (m : Alternating.Machine Q T Γ) (w : List T) (letters : List Γ)
    (n : Nat) : Bool :=
  decideAccepts m w (targetEmptyStack m w letters) n

/-- The decision for acceptance by final state. -/
def decideFinalState (m : Alternating.Machine Q T Γ) (w : List T) (letters : List Γ)
    (F : List Q) (n : Nat) : Bool :=
  decideAccepts m w (targetFinalState m w letters F) n

/-- The decision for acceptance by final state and empty stack. -/
def decideFinalStateEmptyStack (m : Alternating.Machine Q T Γ) (w : List T)
    (letters : List Γ) (F : List Q) (n : Nat) : Bool :=
  decideAccepts m w (targetFinalStateEmptyStack m w letters F) n

/-- One more round of the solver adds nothing: the decidable stability check the bridge
takes in place of the round bound. -/
abbrev Stable (m : Alternating.Machine Q T Γ) (w : List T)
    (A₀ : Automaton ((Q × Nat) ⊕ Unit) Γ) (n : Nat) : Prop :=
  ∀ e ∈ (satStep (solverStates m w) (ofMachine m w) (solve m w A₀ n)).edges,
    e ∈ (solve m w A₀ n).edges

end Roots

end Silmaril.Computability.Pds.Bridge
