module

public import Silmaril.SSA.LocalDivergence.Standard.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Standard.Outcomes

/-! Standard instructions of Neel Krishnaswami's concurrent SSA calculus.
See NOTICES/KrishnaswamiSSA for the source and attribution. -/

public section
namespace SSA.LocalDivergence.Standard
open Nom Pool Ref SSA.Std
variable {A : Type} [DecidableEq A] [Infinite A]

/-- Read, write, allocation and free have at most one nominal outcome.
The scheduler has two. -/
theorem heap_finite (a : (asig A).Act) (w : Heap A) {O}
    (h : (mach A).step a w = some O) : O.Finite :=
  Proofs.heap_finite a w h

/-- In the machine of typed threads, a nonfaulting instruction has finite
nominal outcomes exactly when it passes the inhale test. -/
theorem thread_finite_iff (a : (model A).sig.Act) (w : Heap A) {O}
    (h : (model A).Mt.step a w = some O) : O.Finite ↔ FiniteInhale w a :=
  Proofs.thread_finite_iff a w h

end SSA.LocalDivergence.Standard
