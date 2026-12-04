module

public import Silmaril.Computability.Pds.Clause.Thms

/-!
# The clause, run

The kernel runs the machine on real `Encode.encQuery` encodings: one that satisfies every
condition the machine checks, and five that fail exactly one each — a rule's source, popped
symbol or target location, an edge's source or letter, and an obligation. **Each is rejected in
a different sweep**, which the step counts show.

Two of them are *tagged* mismatches, which is what the serialized-state key buys: an obligation
`inr 1` is **not** the declared state `inl 1` even though they share an index, and an obligation
`inl 1` *is* declared but is a control **root**, which `Checker.edgeNoRoot` forbids — and that
query even passes `Encode.Query.wellFormed`, which has no such condition.
-/

set_option maxRecDepth 1000000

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

/-- A complete query satisfying every condition the machine checks. -/
def q1 : Query where
  states := [Sum.inl 1, Sum.inl 2, Sum.inr 0]
  letters := [0, 1]
  rules := [⟨1, 0, [⟨2, [1]⟩]⟩, ⟨2, 1, []⟩]
  edges := [⟨Sum.inl 1, 0, [Sum.inr 0]⟩]
  final := [Sum.inr 0]
  queryState := Sum.inl 1
  stack := [0]

/-- An **edge source** that was never declared. -/
def q2 : Query := { q1 with edges := [⟨Sum.inl 5, 0, [Sum.inr 0]⟩] }

/-- An **edge letter** outside the alphabet. -/
def q3 : Query := { q1 with edges := [⟨Sum.inl 1, 7, [Sum.inr 0]⟩] }

/-- An **obligation that is a control root** — declared, but `Checker.edgeNoRoot` forbids it.
A tagged mismatch the index alone cannot see. -/
def q4 : Query := { q1 with edges := [⟨Sum.inl 1, 0, [Sum.inl 1]⟩] }

/-- An **obligation with a declared index but the other tag**: `inr 1` is not `inl 1`. -/
def q5 : Query := { q1 with edges := [⟨Sum.inl 1, 0, [Sum.inr 1]⟩] }

/-- A **rule source** that was never declared. -/
def q6 : Query := { q1 with rules := [⟨7, 0, [⟨2, [1]⟩]⟩, ⟨2, 1, []⟩] }

/-- Their encodings, as bits. -/
def b1 : List Bool := tokensBits (encQuery q1)

/-- The second query's encoding. -/
def b2 : List Bool := tokensBits (encQuery q2)

/-- The third query's encoding. -/
def b3 : List Bool := tokensBits (encQuery q3)

/-- The fourth query's encoding. -/
def b4 : List Bool := tokensBits (encQuery q4)

/-- The fifth query's encoding. -/
def b5 : List Bool := tokensBits (encQuery q5)

/-- The sixth query's encoding. -/
def b6 : List Bool := tokensBits (encQuery q6)

/-- The machine's initial configuration on a bit string. -/
def start (bs : List Bool) : TM2.Cfg alph QLbl St :=
  cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr

/-- What we observe after `k` transitions: whether the machine has halted, its state, and
whether the encoding is intact on the input stack with the output stack empty. -/
def obs (bs : List Bool) (k : Nat) : Option (Bool × St × Bool × Bool) :=
  (runSteps clProgram k (start bs)).map fun c =>
    (c.l.isNone, c.var, c.stk Stk.inp == bs, c.stk Stk.out == [])

/-! ## Every condition holds

A hundred and twenty bits of `Encode.encQuery`, decoded and then checked by **six sweeps**. -/

example : b1.length = 120 := by decide

example : decQuery (encQuery q1) = some q1 := by decide

example : Checker.valid q1 = true := by decide

example : rulesClause q1 = true := by decide

example : edgeClause q1 = true := by decide

example : clLang b1 = true := by decide

/-- The machine accepts in exactly 6234 transitions, with the **encoding intact** on the input
stack and the output stack empty — the configuration a further clause's first pass expects. -/
example : obs b1 6234 = some (true, St.accept, true, true) := by decide

/-- And a 6235th transition is unavailable. -/
example : runSteps clProgram 6235 (start b1) = none := by decide

/-! ## One failure per sweep

The six conditions are decided in order — rule sources, rule pops, rule targets, edge sources,
edge letters, obligations — so where a query fails is visible in the step count. -/

example : clLang b6 = false := by decide

example : obs b6 792 = some (true, St.reject, false, false) := by decide

example : clLang b2 = false := by decide

example : obs b2 4496 = some (true, St.reject, false, false) := by decide

example : clLang b3 = false := by decide

example : obs b3 5575 = some (true, St.reject, false, false) := by decide

/-! ## Tagged mismatches

Both of these fail only in the sixth sweep, and only because the key carries its tag. -/

example : clLang b4 = false := by decide

example : obs b4 5925 = some (true, St.reject, false, false) := by decide

example : clLang b5 = false := by decide

example : obs b5 5931 = some (true, St.reject, false, false) := by decide

/-- `q4`'s obligation `inl 1` **is** a declared state — the membership scan finds it — and the
round still rejects, on the key's tag. -/
example : (Sum.inl 1 : Nat ⊕ Nat) ∈ q4.states := by decide

/-- And `q4` passes `Encode.Query.wellFormed`, which has no auxiliary-state condition, while
`Checker.valid` and this machine reject it. -/
example : q4.wellFormed = true := by decide

example : Checker.valid q4 = false := by decide

/-- `q5`'s obligation `inr 1` shares its index with the declared `inl 1` and is **not** it. -/
example : (Sum.inr 1 : Nat ⊕ Nat) ∉ q5.states := by decide

example : (Sum.inl 1 : Nat ⊕ Nat) ∈ q5.states := by decide

example : Checker.valid q5 = false := by decide

/-! ## Syntax is still rejected in full -/

example : clLang (b1.take 40) = false := by decide

example : ((runSteps clProgram 48 (start (b1.take 40))).map fun c => (c.l.isNone, c.var))
    = some (true, St.reject) := by decide

example : clLang (b1 ++ [false, true]) = false := by decide

example : ((runSteps clProgram 144 (start (b1 ++ [false, true]))).map fun c =>
    (c.l.isNone, c.var)) = some (true, St.reject) := by decide

example : clLang ([] : List Bool) = false := by decide

/-! ## What canonicality is, and is not

The obligations' **scope** is decided here; `Checker.edgeOk`'s canonicality conjunct is not.
`canonWalk` is its specification — and these two runs show the difference: the obligation list
of `q1`'s edge is canonical, while a permuted one is not, even though both are in scope. -/

example : Saturation.canon q1.states [Sum.inr 0] = [Sum.inr 0] := by decide

example : canonWalk [Sum.inr 0] q1.states [Sum.inr 0] = true := by decide

example : canonWalk [Sum.inl 1, Sum.inr 0] q1.states [Sum.inr 0, Sum.inl 1] = false := by
  decide

/-- Out of order, every obligation is still declared — so this machine accepts the encoding
while the canonicality conjunct fails. -/
example : [Sum.inr 0, Sum.inl 1] ≠ Saturation.canon q1.states [Sum.inr 0, Sum.inl 1] := by
  decide

/-- And when the declared states repeat, a canonical obligation list repeats with them. -/
example : Saturation.canon [Sum.inl 0, Sum.inl 0] [Sum.inl 0]
    = [(Sum.inl 0 : Nat ⊕ Nat), Sum.inl 0] := by decide

/-! ## The bound

Uniform and explicit, and very loose: the actual accepting run is 6234 transitions. -/

example : clBound b1.length = 2790438848 := by decide

end Silmaril.Computability.Pds.Clause.Examples
