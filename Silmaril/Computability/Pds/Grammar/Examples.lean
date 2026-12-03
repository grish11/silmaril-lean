module

public import Silmaril.Computability.Pds.Grammar.Thms

/-!
# The compiled machines, run

The kernel executes the rule machine on the bits of real `Encode.encRule` encodings — one
with a nested push list, one with two targets, one with no targets at all — and on truncated,
trailing and odd input. The nesting of the counter stacks is exhibited as a configuration, and
the tagged branch is run on `Encode.encState`.
-/

@[expose] public section

namespace Silmaril.Computability.Pds.Grammar.Examples

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Grammar
open Turing

/-! ## The shapes of the rule grammar

The compiler's side conditions, computed: the target list's counter is one its element does
not touch, and the element does use the next counter down. -/

example : fTargets.uses Ctr.c0 = true := by decide

example : fTarget.uses Ctr.c0 = false := by decide

example : fTarget.uses Ctr.c1 = true := by decide

example : fRule.entry = RLbl.src1 := rfl

example : fRule.exit = RLbl.done := rfl

/-! ## A rule with a nested push list

`⟨1, 0, [⟨2, [1]⟩]⟩`: twenty-four bits of `Encode.encRule`. -/

/-- The bits of the rule `⟨1, 0, [⟨2, [1]⟩]⟩`. -/
def bitsR : List Bool := tokensBits (encRule ⟨1, 0, [⟨2, [1]⟩]⟩)

example : bitsR.length = 24 := by decide

/-- **The machine's input is the grammar's encoding**, and the compiled specification reads
exactly what `Encode.decRule` reads. -/
example : specRule bitsR = some ((1, 0, [(2, [1])]), []) := by decide

example : ruleLang bitsR = true := by decide

example : costRuleB (1, 0, [(2, [1])]) + 1 = 29 := by decide

/-- Twenty-nine transitions and the machine accepts. -/
example : ((runSteps ruleProgram 29 (cfg .start RLbl.src1 bitsR [] noCtr)).map fun c =>
    (c.var, c.l)) = some (St.accept, none) := by decide

/-- The output stack is the whole input, reversed, and both counters are empty again. -/
example : ((runSteps ruleProgram 29 (cfg .start RLbl.src1 bitsR [] noCtr)).map fun c =>
    (c.stk Stk.out == bitsR.reverse, c.stk Stk.inp,
      c.stk (Stk.ctr .c0), c.stk (Stk.ctr .c1)))
    = some (true, [], [], []) := by decide

/-- A thirtieth transition is unavailable, and the bound for twenty-four bits is fifty. -/
example : runSteps ruleProgram 30 (cfg .start RLbl.src1 bitsR [] noCtr) = none := by decide

example : 2 * bitsR.length + 2 = 50 := by decide

/-! ## Two targets, and the counters nested

`⟨0, 1, [⟨2, [0, 3]⟩, ⟨1, []⟩]⟩`: while the first target's push list is being read, the outer
counter still holds the target that is pending and the inner one the push elements — the two
depths at once, on distinct stacks. -/

/-- The bits of a rule with two targets. -/
def bitsR4 : List Bool := tokensBits (encRule ⟨0, 1, [⟨2, [0, 3]⟩, ⟨1, []⟩]⟩)

example : bitsR4.length = 40 := by decide

example : costRuleB (0, 1, [(2, [0, 3]), (1, [])]) + 1 = 48 := by decide

/-- **Both counters loaded at once**: at the push list's loop, one target pending and two push
elements to go. -/
example : ((runSteps ruleProgram 25 (cfg .start RLbl.src1 bitsR4 [] noCtr)).map fun c =>
    (c.l, (c.stk (Stk.ctr .c0)).length, (c.stk (Stk.ctr .c1)).length))
    = some (some RLbl.ploop, 1, 2) := by decide

/-- And the whole rule is read in exactly forty-eight transitions, both counters empty. -/
example : ((runSteps ruleProgram 48 (cfg .start RLbl.src1 bitsR4 [] noCtr)).map fun c =>
    (c.var, c.stk Stk.out == bitsR4.reverse, c.stk (Stk.ctr .c0), c.stk (Stk.ctr .c1)))
    = some (St.accept, true, [], []) := by decide

example : runSteps ruleProgram 49 (cfg .start RLbl.src1 bitsR4 [] noCtr) = none := by decide

/-! ## A rule with no targets

The counted loop's zero case: six bits, eight transitions. -/

/-- The bits of `⟨0, 0, []⟩`. -/
def bitsR3 : List Bool := tokensBits (encRule ⟨0, 0, []⟩)

example : bitsR3.length = 6 := by decide

example : costRuleB (0, 0, []) + 1 = 8 := by decide

example : ((runSteps ruleProgram 8 (cfg .start RLbl.src1 bitsR3 [] noCtr)).map fun c =>
    (c.var, c.l)) = some (St.accept, none) := by decide

example : runSteps ruleProgram 9 (cfg .start RLbl.src1 bitsR3 [] noCtr) = none := by decide

/-! ## Truncated, trailing and odd input

The complete-input policy: a prefix of an encoding is rejected inside the fields, and extra
bits after a complete encoding are rejected at the finish. -/

example : ruleLang (bitsR.take 23) = false := by decide

example : runSteps ruleProgram 28 (cfg .start RLbl.src1 (bitsR.take 23) [] noCtr) = none := by
  decide

/-- Trailing bits: the whole rule is read, and the finish **rejects** because the input is not
exhausted. -/
example : ruleLang (bitsR ++ [false, false]) = false := by decide

example : ((runSteps ruleProgram 29
    (cfg .start RLbl.src1 (bitsR ++ [false, false]) [] noCtr)).map fun c => (c.var, c.l))
    = some (St.reject, none) := by decide

/-- An odd single bit. -/
example : ruleLang [false] = false := by decide

example : ((runSteps ruleProgram 2 (cfg .start RLbl.src1 [false] [] noCtr)).map fun c =>
    (c.var, c.l)) = some (St.reject, none) := by decide

example : ruleLang ([] : List Bool) = false := by decide

/-! ## The tagged branch

`Encode.encState (Sum.inr 2)`: the tag `r`, then the number. -/

/-- The bits of the state `Sum.inr 2`. -/
def bitsS : List Bool := tokensBits (encState (Sum.inr 2))

example : specState bitsS = some (Sum.inr 2, []) := by decide

example : stateLang bitsS = true := by decide

example : costStateB (Sum.inr 2) + 1 = 9 := by decide

example : ((runSteps stateProgram 9 (cfg .start SLbl.t1 bitsS [] noCtr)).map fun c =>
    (c.var, c.stk Stk.out == bitsS.reverse)) = some (St.accept, true) := by decide

/-- A `u` tag is not a state tag. -/
example : stateLang (tokensBits [Tok.u, Tok.s]) = false := by decide

/-! ## From the `Program` initialization path -/

example : (Turing.initList ruleReader bitsR).stk Stk.inp = bitsR := rfl

example : ((runSteps ruleProgram 29 (Turing.initList ruleReader bitsR)).map fun c =>
    (c.var, c.stk Stk.out == bitsR.reverse)) = some (St.accept, true) := by
  rw [ruleReader_initList]
  decide

end Silmaril.Computability.Pds.Grammar.Examples
