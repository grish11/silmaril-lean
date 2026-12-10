module

public import Silmaril.Calculi.Forsp.Spec
public import Silmaril.Calculi.Forsp.Machine
import Silmaril.Proofs.Calculi.Forsp.Dispatch
import Silmaril.Proofs.Calculi.Forsp.Execution
import Silmaril.Proofs.Calculi.Forsp.Prefixes

/-! # Forsp execution and composition theorems -/

public section
namespace Silmaril.Calculi.Forsp

variable {S D P W : Type} [DecidableEq S] {rules : Rules S W} {rel : PrimSpec S D P W}
variable {c c' : ListConfig S D P W} {r : ListResult S D P W} {n m : Nat}

theorem Step.single (h : Step rules rel c r) : Runs rules rel 1 c r :=
  Proofs.single h

/-- Append an arbitrary continuation without changing the prefix cost. -/
theorem Runs.append (h : Runs rules rel n c (.more c')) (k : Runs rules rel m c' r) :
    Runs rules rel (n + m) c r :=
  Proofs.append h k

theorem Step.save (h : Step rules rel c r) (frames : List (Obj S D P × Env S D P)) :
    Step rules rel (c.save frames) (r.save frames) :=
  Proofs.stepSave h frames

/-- Execute under arbitrary saved frames. A final return restores the first
frame's environment and code, retaining the callee's stack and world. -/
theorem Runs.save (h : Runs rules rel n c r) (frames : List (Obj S D P × Env S D P)) :
    Runs rules rel n (c.save frames) (r.save frames) :=
  Proofs.runsSave h frames

theorem Runs.save_more (h : Runs rules rel n c (.more c'))
    (frames : List (Obj S D P × Env S D P)) :
    Runs rules rel n (c.save frames) (.more (c'.save frames)) :=
  h.save frames

theorem Runs.returnTo {st : ListStore S D P W} (h : Runs rules rel n c (.done st))
    (rest : Obj S D P) (env : Env S D P) (k : List (Obj S D P × Env S D P)) :
    Runs rules rel n (c.save ((rest, env) :: k))
      (.more ⟨.code rest, { st with env }, k⟩) :=
  h.save ((rest, env) :: k)

variable {f : ListHandler S D P W}

theorem step_iff : Step rules (graph f) c r ↔ step rules f c = r :=
  Proofs.stepIff

theorem Step.deterministic {r' : ListResult S D P W}
    (h : Step rules (graph f) c r) (h' : Step rules (graph f) c r') : r = r' :=
  (step_iff.mp h).symm.trans (step_iff.mp h')

theorem not_stuck : ¬ Stuck rules (graph f) c :=
  fun h => h ⟨_, step_iff.mpr rfl⟩

/-- Soundness and completeness at a fixed budget. -/
theorem run_iff : Within rules (graph f) n c r ↔ run rules f n c = r :=
  Proofs.runIff

theorem run_more_iff : Runs rules (graph f) n c (.more c') ↔ run rules f n c = .more c' :=
  Proofs.moreIff

theorem run_terminal_iff (hr : r.terminal) :
    (∃ i, i ≤ n ∧ Runs rules (graph f) i c r) ↔ run rules f n c = r :=
  Proofs.terminalIff hr

/-- A single exhausted budget is inconclusive. Exhaustion at *every* budget
characterizes an infinite execution for a total deterministic handler. -/
theorem diverges_iff : Diverges rules (graph f) c ↔ ∀ n, ∃ d, run rules f n c = .more d :=
  Proofs.divergesIff

/-- Resume a suspended run or retain a terminal result. No storage laws needed. -/
theorem run_add {E K : Type} [EnvOps S (Obj S D P) E] [StackOps (Obj S D P) K]
    (rules : Rules S W) (h : Handler S D P E K W) (i j : Nat) (c : Config S D P E K W) :
    run rules h (i + j) c = match run rules h i c with
      | .more c' => run rules h j c'
      | r => r :=
  Proofs.runAdd rules h i j c

end Silmaril.Calculi.Forsp
