module

public import Silmaril.Calculi.Forsp.Spec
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

end Silmaril.Calculi.Forsp
