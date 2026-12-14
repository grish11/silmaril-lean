module

public import Silmaril.Machine.PomsetRun.While.Thms
public import Silmaril.Semantics.SparcTso.WhilePO.Thms
public import Silmaril.X86.MemoryModel.PomsetRun.Thms
import Silmaril.Proofs.X86.MemoryModel.PomsetRun.WhileSC.Comparison

/-! # SC observation of the guarded program-order interpretation -/

public section

namespace Silmaril.X86.MemoryModel.PomsetRun.WhileSC

open Silmaril.Machine.PomsetRun.While Silmaril.Semantics.SparcTso
open WhilePO SparcTsoSC
open Silmaril.Memory (Event Execution)

universe u

variable {T X V : Type u} [DecidableEq X] {c : Cmd X V}
variable {s t : X → V} {es : List (Event T X V)}

/-- Keep the same instruction word, both heaps and a program-order witness. -/
theorem finishes_iff :
    Finishes scProgram (program c) s es t ↔
      (∃ P ∈ c.ppo, Nonempty (SCLinearization P es)) ∧ Execution Silmaril.Memory.SC.Step s es t :=
  Proofs.finishes_iff

/-- Hiding only the endpoint gives exactly the existing SC trace set. -/
theorem finishes_iff_scRuns :
    (∃ t, Finishes scProgram (program c) s es t) ↔ es ∈ scRuns c s :=
  Proofs.finishes_iff_scRuns

theorem finishes_while_iff (b : BExp X V) :
    Finishes scProgram (program (.whileDo b c)) s es t ↔
      ∃ n, Finishes scProgram (unrollPo b c.ppo n) s es t :=
  Proofs.finishes_while_iff b

/-- The instruction stream must match a full schedule of a member of this
program, and every SC step must hold along the specified heap path. -/
theorem runsForever_iff {a : ℕ → Event T X V} {path : ℕ → X → V} :
    RunsForever scProgram (program c) a path ↔
      (∃ P ∈ c.ppo, ∃ e : ℕ ≃ P.E,
        (∀ i j, P.lt (e i) (e j) → i < j) ∧ (∀ i, P.label (e i) = eventAct (a i))) ∧
      ∀ i, Silmaril.Memory.SC.Step (path i) (a i) (path (i + 1)) :=
  Proofs.runsForever_iff

end Silmaril.X86.MemoryModel.PomsetRun.WhileSC
