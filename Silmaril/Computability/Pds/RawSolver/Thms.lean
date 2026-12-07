module

public import Silmaril.Computability.Pds.RawSolver.Defs
public import Silmaril.Computability.Pds.PackSolver.Thms
public import Silmaril.Computability.Pds.Preflight.Thms
public import Silmaril.Computability.Pds.RawClass.Thms
import Silmaril.Proofs.Computability.Pds.RawSolver

/-!
# The raw PDS solver: what it decides

* **Rejection** (`rawSolver_reject`). Every raw list the validator rejects — odd, truncated,
  malformed, trailing, or decoding to a query that fails `Checker.valid` — halts answering
  `false`, within the validator's own polynomial `Clause.clBound |bs|`.
* **A valid query with duplicate-free declarations** (`rawSolver_valid`): the validator, the packer,
  the handoff, the prepared query machine on the shared frame and the answer read, halting with
  the **exact** reachability answer within `2 ^ (1024 * (|bs| + 1))` transitions.
* **The decision** (`rawSolver_decides_of_nodup`): on every raw list whose decoded query, if valid,
  declares no state twice, the solver halts within the clock with exactly `rawReach bs`.

* **The remaining obligation, isolated** (`rawSolver_of_frameRuns`,
  `exptime_rawReach_of_frameRuns`):
  `Task.rawSolver`, and with it `Complexity.EXPTIME .binary (natLanguage rawReach)`, follow from
  `Task.frameRuns`. That is `FrameRun q` — the prepared query machine's bounded, exact run on the
  frame of `q` — for **every** valid query. `run_of_nodup` proves it from #7944 whenever the
  declarations are duplicate-free.

**What is still open.** `Checker.valid` allows a declaration list with repeated states, and
#7944's discharge of the prepared query's charges (`Store.PreparedValid.nodup`) does not.
`Task.frameRuns` is therefore **not** proved, and neither is `RawClass.Task.rawSolver`. The
machine is not changed for those queries. It runs them, and the kernel regressions include one,
but its answer and bound there are not proved.
-/

public section

namespace Silmaril.Computability.Pds.RawSolver

open Silmaril.Computability
open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Represent
open Silmaril.Computability.Pds.RawClass
open Silmaril.Computability.Pds.PackSolver
open Silmaril.Computability.Pds.Preflight
open Silmaril.Computability.UniformHaltingClock

/-- The solver starts where the preflight starts, `wProgram`'s stacks empty. -/
theorem initList_rawSolver (bs : List Bool) :
    Turing.initList rawSolver.tm (bs.map rawSolver.inputSymbol)
      = frontCfg (Turing.initList (preflight packDown) bs) Store.wStart (fun _ => []) :=
  Proofs.Computability.Pds.RawSolver.initList_rawSolver bs

/-- **The clock covers the whole charge**: the validator's polynomial, the packer's linear
charge and two transitions, and the prepared query's single exponential in a frame at most
half the input. -/
theorem total_le (m n a b c : Nat) (ha : a ≤ Clause.clBound m) (hb : b ≤ 5 * m + 24)
    (hn : 2 * n ≤ m + 12) (hc : c ≤ 2 ^ (129 * (n + 1)) + 2) :
    a + b + c ≤ rawClock.exponentialBudget m :=
  Proofs.Computability.Pds.RawSolver.total_le m n a b c ha hb hn hc

/-- **Everything the validator rejects, the solver rejects**, in the validator's own count. -/
theorem rawSolver_reject {bs : List Bool} (hc : Clause.clLang bs = false) :
    ∃ steps, RawReturns rawSolver bs false steps ∧ steps ≤ Clause.clBound bs.length :=
  Proofs.Computability.Pds.RawSolver.rawSolver_reject hc

/-- #7944 gives the frame run on a valid query with duplicate-free declarations. -/
theorem run_of_nodup {q : Query} (hv : Checker.valid q = true) (hnd : q.states.Nodup) :
    FrameRun q :=
  Proofs.Computability.Pds.RawSolver.run_of_nodup hv hnd

/-- **The whole solver on a valid query whose frame run is known.** -/
theorem rawSolver_valid_of_run {bs : List Bool} {q : Query} (h : Raw.rawQuery bs = some q)
    (hv : Checker.valid q = true) (ht : FrameRun q) :
    ∃ result steps, RawReturns rawSolver bs result steps ∧
      steps ≤ rawClock.exponentialBudget bs.length ∧
      (result = true ↔ q.system.Reaches (Saturation.configSet q.automaton)
        (Checker.queryConfig q)) :=
  Proofs.Computability.Pds.RawSolver.rawSolver_valid_of_run h hv ht

/-- The decision on one raw list, given the frame run of its decoded query when that query is
valid. -/
theorem rawSolver_decides_of (bs : List Bool)
    (ht : ∀ q, Raw.rawQuery bs = some q → Checker.valid q = true → FrameRun q) :
    ∃ result steps, RawReturns rawSolver bs result steps ∧
      steps ≤ rawClock.exponentialBudget bs.length ∧ (result = true ↔ rawReach bs) :=
  Proofs.Computability.Pds.RawSolver.rawSolver_decides_of bs ht

/-- **`Task.rawSolver`, from the one remaining obligation.** -/
theorem rawSolver_of_frameRuns (ht : Task.frameRuns) : Task.rawSolver :=
  Proofs.Computability.Pds.RawSolver.rawSolver_of_frameRuns ht

/-- **The class statement, from the one remaining obligation.** -/
theorem exptime_rawReach_of_frameRuns (ht : Task.frameRuns) :
    Complexity.EXPTIME .binary (natLanguage rawReach) :=
  exptime_rawReach_of (rawSolver_of_frameRuns ht)

/-- **The whole solver on a valid query with duplicate-free declarations.** -/
theorem rawSolver_valid {bs : List Bool} {q : Query} (h : Raw.rawQuery bs = some q)
    (hv : Checker.valid q = true) (hnd : q.states.Nodup) :
    ∃ result steps, RawReturns rawSolver bs result steps ∧
      steps ≤ rawClock.exponentialBudget bs.length ∧
      (result = true ↔ q.system.Reaches (Saturation.configSet q.automaton)
        (Checker.queryConfig q)) :=
  Proofs.Computability.Pds.RawSolver.rawSolver_valid h hv hnd

/-- **The decision**, on every raw list whose decoded query, if valid, has duplicate-free
declarations. -/
theorem rawSolver_decides_of_nodup (bs : List Bool)
    (hnd : ∀ q, Raw.rawQuery bs = some q → Checker.valid q = true → q.states.Nodup) :
    ∃ result steps, RawReturns rawSolver bs result steps ∧
      steps ≤ rawClock.exponentialBudget bs.length ∧ (result = true ↔ rawReach bs) :=
  Proofs.Computability.Pds.RawSolver.rawSolver_decides_of_nodup bs hnd

end Silmaril.Computability.Pds.RawSolver

end
