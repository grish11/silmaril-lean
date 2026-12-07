module

public import Silmaril.Computability.Pds.PackSolver.Defs
public import Silmaril.Computability.Pds.Pack.Thms
public import Silmaril.Computability.Pds.Store.Uniform.Thms
public import Silmaril.Computability.Pds.Checker.Thms
import Silmaril.Proofs.Computability.Pds.PackSolver

/-!
# The packer, handed to the prepared query machine: the theorems

* **Transition preservation.** `stepAux_front` and `stepAux_back`: a lifted statement does on the
  joined stacks exactly what the original does on its own. The front's `frame` is the joined
  machine's `cand`, and the stacks the original does not own are left unchanged.
* **Exact runs.** `front_running` and `front_halted` carry the front's runs over with the same
  step count. This works because the front halts at its handoff, so the handoff label cannot be
  passed before the end. `back_run` carries `wProgram`'s runs over, with a halt landing on the
  answer read.
* **Explicit overhead.** `step_hand` (the jump to `wProgram`) and `step_read` (the answer token
  into the state) are one transition each.
* **The shared frame.** `hand_stacks` shows that the packer's handoff stacks are exactly
  `wProgram`'s entry stacks, with `queryFrame` on `cand` and everything else empty.
* **The PackSolver.** `packSolve_run` covers raw bits that `rawQuery` decodes to a `Checker.valid`
  query with a **duplicate-free declaration list**. Under those conditions the joined machine
  halts with the exact reachability answer. It takes the packer's linear charge, two transitions
  and the prepared query's `2 ^ (129 * (|frame| + 1))` (#7944). The `Nodup` premise is #7944's
  `PreparedValid.nodup`. `Checker.valid` does not imply it.
-/

public section

namespace Silmaril.Computability.Pds.PackSolver

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Grammar
open Silmaril.Computability.Pds.Pack
open Silmaril.Computability.Pds.Store
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Wire
open Turing

variable {Λf : Type}

/-- A front statement does on the joined stacks what it does on the packer's. -/
theorem stepAux_front (q : TM2.Stmt palph Λf St) (v : St) (w : WSt)
    (S : ∀ k : PStk, List (palph k)) (W : WStk → List WSym) :
    TM2.stepAux (frontStmt q) (v, w) (frontStk S W) = frontCfg (TM2.stepAux q v S) w W :=
  Proofs.Computability.Pds.PackSolver.stepAux_front q v w S W

/-- A `wProgram` statement does on the joined stacks what it does on its own. -/
theorem stepAux_back (q : TM2.Stmt wAlph WLbl WSt) (st : St) (w : WSt)
    (P : ∀ k : PStk, List (palph k)) (S : WStk → List WSym) :
    TM2.stepAux (backStmt (Λf := Λf) q) (st, w) (backStk P S)
      = backCfg (TM2.stepAux q w S) st P :=
  Proofs.Computability.Pds.PackSolver.stepAux_back q st w P S

section Runs

variable [DecidableEq Λf] (F : Λf → TM2.Stmt palph Λf St) (hand : Λf)

/-- **Front runs that end running carry over exactly**, if the front halts at its handoff. -/
theorem front_running (hH : ∀ v S, (TM2.stepAux (F hand) v S).l = none) (w : WSt)
    (W : WStk → List WSym) {k : Nat} {c c' : TM2.Cfg palph Λf St} (h : RunsTo F k c c')
    (hc' : c'.l ≠ none) :
    RunsTo (solveProgram F hand) k (frontCfg c w W) (frontCfg c' w W) :=
  Proofs.Computability.Pds.PackSolver.front_running F hand hH w W k c c' h hc'

/-- **Front runs that halt short of acceptance carry over exactly**, if the handoff halts
accepting. -/
theorem front_halted (hA : ∀ v S, TM2.stepAux (F hand) v S = ⟨none, .accept, S⟩) (w : WSt)
    (W : WStk → List WSym) {k : Nat} {c c' : TM2.Cfg palph Λf St} (h : RunsTo F k c c')
    (hc' : c'.var ≠ .accept) :
    RunsTo (solveProgram F hand) k (frontCfg c w W) (frontCfg c' w W) :=
  Proofs.Computability.Pds.PackSolver.front_halted F hand hA w W k c c' h hc'

/-- **`wProgram`'s runs carry over exactly**, a halt landing on the answer read. -/
theorem back_run (st : St) (P : ∀ k : PStk, List (palph k)) {k : Nat}
    {c c' : TM2.Cfg wAlph WLbl WSt} (h : RunsTo wProgram k c c') :
    RunsTo (solveProgram F hand) k (backCfg c st P) (backCfg c' st P) :=
  Proofs.Computability.Pds.PackSolver.back_run F hand st P k c c' h

/-- **The handoff**: one transition. -/
theorem step_hand (v : St) (S : ∀ k : PStk, List (palph k)) (w : WSt) (W : WStk → List WSym) :
    TM2.step (solveProgram F hand) (frontCfg ⟨some hand, v, S⟩ w W)
      = some ⟨some (.inr (some .fg0)), (v, w), frontStk S W⟩ :=
  Proofs.Computability.Pds.PackSolver.step_hand F hand v S w W

/-- **The answer read**: one transition. -/
theorem step_read (st : St) (w : WSt) (P : ∀ k : PStk, List (palph k)) (b : Bool)
    (S : WStk → List WSym) (hS : S .key = [bitSym b]) :
    TM2.step (solveProgram F hand) (backCfg ⟨none, w, S⟩ st P)
      = some ⟨none, (if b then .accept else .reject, w),
          backStk P (Function.update S .key [])⟩ :=
  Proofs.Computability.Pds.PackSolver.step_read F hand st w P b S hS

end Runs

/-- **The shared frame**: at the packer's handoff, the joined stacks are `wProgram`'s entry. -/
theorem hand_stacks (Fr : List WSym) :
    frontStk (pcfg .start .hand [] [] noCtr (handE Fr)).stk (fun _ => [])
      = backStk emptyP (wska [] [] [] [] Fr [] [] [] [] []) :=
  Proofs.Computability.Pds.PackSolver.hand_stacks Fr

/-- **Validity plus duplicate-free declarations is #7944's prepared validity.** -/
theorem preparedValid_of {q : Query} (hv : Checker.valid q = true) (hnd : q.states.Nodup) :
    PreparedValid q.states q.letters q.system q.automaton q.queryState :=
  Proofs.Computability.Pds.PackSolver.preparedValid_of hv hnd

/-- **From any front's handoff, through any halting `wProgram` run on the shared frame, to the
answer read**: the run's own transitions plus the join's two. -/
theorem from_hand_run [DecidableEq Λf] (F : Λf → TM2.Stmt palph Λf St) (hand : Λf)
    {Fr X : List WSym} {j : Nat} {b : Bool} {w' : WSt}
    (hrun : RunsTo wProgram j (wcfg .fg0 wStart (wska [] [] [] [] Fr [] [] [] [] []))
      (whlt w' (wska [bitSym b] [] X [] [] [] [] [] [] []))) :
    RunsTo (solveProgram F hand) (1 + j + 1)
      (frontCfg ⟨some hand, .start, (pcfg .start .hand [] [] noCtr (handE Fr)).stk⟩ wStart
        (fun _ => []))
      ⟨none, (if b then .accept else .reject, w'),
        backStk emptyP (Function.update (wska [bitSym b] [] X [] [] [] [] [] [] []) .key [])⟩ :=
  Proofs.Computability.Pds.PackSolver.from_hand_run F hand hrun

/-- **From any front's handoff to the exact answer**, for a valid query with duplicate-free
declarations: at most `2 ^ (129 * (|frame| + 1)) + 2` transitions. -/
theorem from_hand [DecidableEq Λf] (F : Λf → TM2.Stmt palph Λf St) (hand : Λf) {q : Query}
    (hv : Checker.valid q = true) (hnd : q.states.Nodup) :
    ∃ (j : Nat) (b : Bool) (w' : WSt) (S' : ∀ k : OStk, List (oalph k)),
      j ≤ 2 ^ (129 * ((queryFrame q.states q.system q.automaton q.letters q.queryState q.stack
          []).length + 1)) + 2 ∧
      RunsTo (solveProgram F hand) j
        (frontCfg ⟨some hand, .start, (pcfg .start .hand [] [] noCtr (handE (queryFrame q.states
          q.system q.automaton q.letters q.queryState q.stack []))).stk⟩ wStart (fun _ => []))
        ⟨none, (if b then .accept else .reject, w'), S'⟩ ∧
      (b = true ↔ q.system.Reaches (Saturation.configSet q.automaton)
        (Checker.queryConfig q)) :=
  Proofs.Computability.Pds.PackSolver.from_hand F hand hv hnd

/-- **The PackSolver.** From the packer's raw start, on bits `rawQuery` decodes to a valid query
with duplicate-free declarations: one bounded run to a halt whose answer is exactly the queried
configuration's reachability. -/
theorem packSolve_run {bs : List Bool} {q : Query} (h : Raw.rawQuery bs = some q)
    (hv : Checker.valid q = true) (hnd : q.states.Nodup) :
    ∃ (j : Nat) (b : Bool) (w' : WSt) (S' : ∀ k : OStk, List (oalph k)),
      j ≤ fullCost q + asmCost (recsAll q) + 2
        + 2 ^ (129 * ((queryFrame q.states q.system q.automaton q.letters q.queryState q.stack
          []).length + 1)) ∧
      RunsTo packSolve j (frontCfg (pcfg .start packEntry bs [] noCtr noRec) wStart (fun _ => []))
        ⟨none, (if b then .accept else .reject, w'), S'⟩ ∧
      (b = true ↔ q.system.Reaches (Saturation.configSet q.automaton)
        (Checker.queryConfig q)) :=
  Proofs.Computability.Pds.PackSolver.packSolve_run h hv hnd

end Silmaril.Computability.Pds.PackSolver

end
