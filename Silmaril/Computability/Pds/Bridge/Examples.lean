module

public import Silmaril.Computability.Pds.Bridge.Thms

/-!
# The decision bridge, run

Two pop-one alternating pushdown automata over a one-symbol stack alphabet, decided on
supplied words by computation.

* `both` branches universally at `start` into two branches that each read the word and then
  drain the stack. Its decisions are checked in all three acceptance modes, accepting and
  rejecting.
* `vacuous` has an **empty universal group** at a state it can step into. That group accepts
  outright, whatever is left of the input and whatever is on the stack, so the machine
  accepts every word — and the decision procedure says so, through the `vacuousRoots` part
  of the compiled target automaton.
-/

@[expose] public section

namespace Silmaril.Computability.Pds.Bridge.Examples

open Silmaril.Computability.Pushdown
open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Bridge

/-- The input alphabet: `a` is read, `b` is read by nothing. -/
inductive Letter where
  /-- The letter the branches read. -/
  | a
  /-- A letter no transition reads. -/
  | b
  deriving DecidableEq, Repr

/-- The one stack symbol. -/
inductive Sym where
  /-- The only stack symbol. -/
  | X
  deriving DecidableEq, Repr

/-- The stack alphabet is covered by this list, which the bridge requires. -/
def letters : List Sym := [.X]

theorem hletters : ∀ γ : Sym, γ ∈ letters := by
  intro γ
  cases γ
  simp [letters]

/-! ## A machine with a universal branch -/

/-- Control states of `both`. -/
inductive St where
  /-- Where the universal group is taken. -/
  | start
  /-- The left branch. -/
  | left
  /-- The right branch. -/
  | right
  deriving DecidableEq, Repr

/-- The ε-move into the left branch. -/
def toLeft : Transition St Letter Sym :=
  { source := .start, read := none, pop := [.X], target := .left, push := [.X] }

/-- The ε-move into the right branch. -/
def toRight : Transition St Letter Sym :=
  { source := .start, read := none, pop := [.X], target := .right, push := [.X] }

/-- The left branch reads one `a`. -/
def readLeft : Transition St Letter Sym :=
  { source := .left, read := some .a, pop := [.X], target := .left, push := [.X] }

/-- The right branch reads one `a`. -/
def readRight : Transition St Letter Sym :=
  { source := .right, read := some .a, pop := [.X], target := .right, push := [.X] }

/-- The left branch may drain the stack. -/
def drainLeft : Transition St Letter Sym :=
  { source := .left, read := none, pop := [.X], target := .left, push := [] }

/-- The right branch may drain the stack. -/
def drainRight : Transition St Letter Sym :=
  { source := .right, read := none, pop := [.X], target := .right, push := [] }

/-- The universal branching group at `start`. -/
def split : Alternating.Universal St Letter Sym := ⟨.start, [toLeft, toRight]⟩

/-- Branch universally, then read `a`s down each branch, then optionally drain. -/
@[reducible] def both : Alternating.Machine St Letter Sym :=
  { start := .start
    initialStack := [.X]
    existential := [readLeft, readRight, drainLeft, drainRight]
    universal := [split] }

theorem popsOne_both : PopsOne both := by
  intro t ht
  simp only [Alternating.Machine.transitions, split, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨Sym.X, rfl⟩

/-! ### Decided, in all three modes

Each check is a computation: `Stable` says a further saturation round adds nothing, which
`decide` discharges, and then the bridge theorem turns the Boolean into an `iff` with
`Alternating.Machine.AcceptsWith`. -/

/-- `a` is accepted by empty stack: both branches read it and drain. -/
theorem accepts_a_emptyStack :
    both.AcceptsWith Config.EmptyStack [Letter.a] :=
  (acceptsWith_iff_decideEmptyStack (n := 6) popsOne_both hletters (by decide)).1 (by decide)

/-- `b` is not: nothing reads it, so no branch can finish the word. -/
theorem not_accepts_b_emptyStack :
    ¬ both.AcceptsWith Config.EmptyStack [Letter.b] := by
  intro h
  have := (acceptsWith_iff_decideEmptyStack (n := 6) popsOne_both hletters (by decide)).2 h
  revert this
  decide

/-- `a` is accepted by final state, in the two branch states. -/
theorem accepts_a_finalState :
    both.AcceptsWith (Config.FinalState {q | q ∈ [St.left, St.right]}) [Letter.a] :=
  (acceptsWith_iff_decideFinalState (n := 6) (F := [St.left, St.right]) popsOne_both
    hletters (by decide)).1 (by decide)

/-- `a` is not accepted by final state `start`: the branches never return there. -/
theorem not_accepts_a_finalState_start :
    ¬ both.AcceptsWith (Config.FinalState {q | q ∈ [St.start]}) [Letter.a] := by
  intro h
  have := (acceptsWith_iff_decideFinalState (n := 6) (F := [St.start]) popsOne_both
    hletters (by decide)).2 h
  revert this
  decide

/-- `a` is accepted by final state and empty stack together. -/
theorem accepts_a_finalStateEmptyStack :
    both.AcceptsWith (Config.FinalStateEmptyStack {q | q ∈ [St.left, St.right]})
      [Letter.a] :=
  (acceptsWith_iff_decideFinalStateEmptyStack (n := 6) (F := [St.left, St.right])
    popsOne_both hletters (by decide)).1 (by decide)

/-! ## A machine with an empty universal group -/

/-- Control states of `vacuous`. -/
inductive Vst where
  /-- Where the machine starts. -/
  | start
  /-- Where the empty universal group sits. -/
  | vac
  deriving DecidableEq, Repr

/-- The ε-move into the vacuous state. -/
def toVac : Transition Vst Letter Sym :=
  { source := .start, read := none, pop := [.X], target := .vac, push := [.X] }

/-- A machine that can step into a state carrying an empty universal group. -/
@[reducible] def vacuous : Alternating.Machine Vst Letter Sym :=
  { start := .start
    initialStack := [.X]
    existential := [toVac]
    universal := [⟨.vac, []⟩] }

theorem popsOne_vacuous : PopsOne vacuous := by
  intro t ht
  simp only [Alternating.Machine.transitions, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  exact ⟨Sym.X, rfl⟩

/-- **The empty universal group accepts outright.** `b` is read by nothing and the stack is
never emptied, yet the machine accepts `b` by empty stack — because the empty group is the
one vacuous acceptance in the model, and it constrains neither the remaining input nor the
stack. The decision procedure agrees, through the `vacuousRoots` part of the compiled
target automaton. -/
theorem vacuous_accepts_b :
    vacuous.AcceptsWith Config.EmptyStack [Letter.b] :=
  (acceptsWith_iff_decideEmptyStack (n := 4) popsOne_vacuous hletters (by decide)).1
    (by decide)

/-- The same word under final-state acceptance at a state the machine never finishes in. -/
theorem vacuous_accepts_b_finalState :
    vacuous.AcceptsWith (Config.FinalState {q | q ∈ ([] : List Vst)}) [Letter.b] :=
  (acceptsWith_iff_decideFinalState (n := 4) (F := ([] : List Vst)) popsOne_vacuous
    hletters (by decide)).1 (by decide)

end Silmaril.Computability.Pds.Bridge.Examples
