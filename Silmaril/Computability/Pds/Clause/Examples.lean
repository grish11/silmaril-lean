module

public import Silmaril.Computability.Pds.Clause.Thms

/-!
# The clause, run

The kernel runs the machine on real `Encode.encQuery` encodings: one whose rules all satisfy
`Checker.ruleOk`, and three that fail one of its three conditions each — a source, a popped
symbol, a target's control location. **Each is rejected in a different sweep**, which is where
the work is, and one of them even passes `Encode.Query.wellFormed`, which never looks at a
rule's targets.
-/

set_option maxRecDepth 200000

@[expose] public section

namespace Silmaril.Computability.Pds.Clause.Examples

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Grammar
open Silmaril.Computability.Pds.Work
open Silmaril.Computability.Pds.Table
open Silmaril.Computability.Pds.Clause
open Turing

/-- A complete query whose two rules both satisfy `Checker.ruleOk`. -/
def q1 : Query where
  states := [Sum.inl 1, Sum.inl 2, Sum.inr 0]
  letters := [0, 1]
  rules := [⟨1, 0, [⟨2, [1]⟩]⟩, ⟨2, 1, []⟩]
  edges := [⟨Sum.inl 1, 0, [Sum.inr 0]⟩]
  final := [Sum.inr 0]
  queryState := Sum.inl 1
  stack := [0]

/-- The same query with the **second rule's popped symbol** not a declared letter. -/
def q2 : Query := { q1 with rules := [⟨1, 0, [⟨2, [1]⟩]⟩, ⟨2, 7, []⟩] }

/-- With the first rule's **target location** not a declared state. -/
def q3 : Query := { q1 with rules := [⟨1, 0, [⟨9, [1]⟩]⟩, ⟨2, 1, []⟩] }

/-- And with the first rule's **source** not declared. -/
def q4 : Query := { q1 with rules := [⟨7, 0, [⟨2, [1]⟩]⟩, ⟨2, 1, []⟩] }

/-- Their encodings, as bits. -/
def b1 : List Bool := tokensBits (encQuery q1)

/-- The second query's encoding. -/
def b2 : List Bool := tokensBits (encQuery q2)

/-- The third query's encoding. -/
def b3 : List Bool := tokensBits (encQuery q3)

/-- The fourth query's encoding. -/
def b4 : List Bool := tokensBits (encQuery q4)

/-- The machine's initial configuration on a bit string. -/
def start (bs : List Bool) : TM2.Cfg alph QLbl St :=
  cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr

/-- What we observe after `k` transitions: whether the machine has halted, its state, and
whether the encoding is intact on the input stack with the output stack empty. -/
def obs (bs : List Bool) (k : Nat) : Option (Bool × St × Bool × Bool) :=
  (runSteps clProgram k (start bs)).map fun c =>
    (c.l.isNone, c.var, c.stk Stk.inp == bs, c.stk Stk.out == [])

/-! ## All three conditions hold

A hundred and twenty bits of `Encode.encQuery`, decoded and then checked by **three sweeps**:
one round per rule for the source and the popped symbol, one per target for the locations. -/

example : b1.length = 120 := by decide

example : decQuery (encQuery q1) = some q1 := by decide

example : Checker.valid q1 = true := by decide

example : rulesClause q1 = true := by decide

example : clLang b1 = true := by decide

/-- The machine accepts in exactly 3788 transitions, with the **encoding intact** on the input
stack and the output stack empty — the configuration a further clause's first pass expects. -/
example : obs b1 3788 = some (true, St.accept, true, true) := by decide

/-- And a 3789th transition is unavailable. -/
example : runSteps clProgram 3789 (start b1) = none := by decide

/-! ## One failure per sweep

The three conditions are decided in order, so where a query fails is visible in the step
count: a bad source fails in the first sweep, a bad popped symbol in the second, a bad target
location in the third — after the first two have passed. -/

example : rulesClause q4 = false := by decide

example : clLang b4 = false := by decide

example : obs b4 792 = some (true, St.reject, false, false) := by decide

example : rulesClause q2 = false := by decide

example : clLang b2 = false := by decide

example : obs b2 2838 = some (true, St.reject, false, false) := by decide

example : rulesClause q3 = false := by decide

example : clLang b3 = false := by decide

example : obs b3 3807 = some (true, St.reject, false, false) := by decide

/-! ## The clause is stronger than `wellFormed`

`q3` decodes perfectly **and** passes `Encode.Query.wellFormed` — which checks a rule's source
and popped symbol but never looks at its targets — while `Checker.valid` and this machine
reject it. -/

example : decQuery (encQuery q3) = some q3 := by decide

example : q3.wellFormed = true := by decide

example : Checker.valid q3 = false := by decide

/-! ## Syntax is still rejected in full

A truncated encoding fails **inside a field**, long before any sweep; trailing bits are read
and rejected **at the finish**, which is `decQuery`'s own completeness requirement. -/

example : clLang (b1.take 40) = false := by decide

example : ((runSteps clProgram 48 (start (b1.take 40))).map fun c => (c.l.isNone, c.var))
    = some (true, St.reject) := by decide

example : clLang (b1 ++ [false, true]) = false := by decide

example : ((runSteps clProgram 144 (start (b1 ++ [false, true]))).map fun c =>
    (c.l.isNone, c.var)) = some (true, St.reject) := by decide

example : clLang ([] : List Bool) = false := by decide

/-! ## The bound

Uniform and explicit, and very loose: the actual run is 3788 transitions. -/

example : clBound b1.length = 1395220034 := by decide

end Silmaril.Computability.Pds.Clause.Examples
