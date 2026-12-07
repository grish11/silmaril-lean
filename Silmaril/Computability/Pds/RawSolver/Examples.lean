module

public import Silmaril.Computability.Pds.RawSolver.Thms
public import Silmaril.Computability.Pds.PackSolver.Examples

/-!
# The raw PDS solver, run in the kernel

The whole program — validator, packer, handoff, prepared query machine, answer read — started
by `Turing.initList` on actual raw bits, stepped by the real `Turing.TM2.step` to its halt.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace Silmaril.Computability.Pds.RawSolver.Examples

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.PackSolver
open Silmaril.Computability.Pds.PackSolver.Examples
open Silmaril.Computability.Pds.RawSolver
open Turing

/-- The raw solver on `bs`: the halting count and its answer. -/
def solve (bs : List Bool) : Option (Nat × Bool) :=
  (runTo rawProgram 10000 0 (Turing.initList rawTM bs)).map fun p => (p.1, answerOf p.2)

/-- **Accepting**: a valid query whose configuration reaches the target set. -/
example : solve (tokensBits (encQuery qA)) = some (3071, true) := by decide

/-- **Rejecting a valid query**: decided by the prepared query machine. -/
example : solve (tokensBits (encQuery qR)) = some (2532, false) := by decide

/-- **Rejecting an invalid query** — the queried state is not a control root — before the packer
ever runs. -/
def qI : Query := { qA with queryState := Sum.inr 0 }

example : Checker.valid qI = false := by decide

example : solve (tokensBits (encQuery qI)) = some (1483, false) := by decide

/-- **Rejecting raw bits that are no query**: a truncation, a trailing odd bit, a trailing
token. -/
example : solve ((tokensBits (encQuery qA)).take 20) = some (26, false) := by decide

example : solve (tokensBits (encQuery qA) ++ [true]) = some (50, false) := by decide

example : solve (tokensBits (encQuery qA ++ [.s])) = some (50, false) := by decide

/-- **Outside the proved fragment**: a valid query declaring `inl 0` twice. The machine answers
it — correctly, as the list-model checker confirms — but no theorem here covers it yet. -/
def qDup : Query := { qA with states := [Sum.inl 0, Sum.inl 0] }

example : Checker.valid qDup = true ∧ Checker.decideEncodedReach (encQuery qDup) = true := by
  decide

set_option maxHeartbeats 2000000 in
example : solve (tokensBits (encQuery qDup)) = some (6218, true) := by decide

/-- The decision theorem, on the accepting raw bits: `rawSolver` returns `true` within the
clock, and that is `rawReach`. -/
example : ∃ result steps,
    Represent.RawReturns rawSolver (tokensBits (encQuery qA)) result steps ∧
    steps ≤ rawClock.exponentialBudget (tokensBits (encQuery qA)).length ∧
    (result = true ↔ RawClass.rawReach (tokensBits (encQuery qA))) :=
  rawSolver_decides_of_nodup _ (fun q hq _ => by
    rw [Raw.rawQuery_encQuery] at hq
    cases hq
    decide)

end Silmaril.Computability.Pds.RawSolver.Examples

end
