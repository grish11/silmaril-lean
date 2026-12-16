module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Boundary.Defs
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Boundary.Proof

/-! # Finite-result equality does not reflect productivity -/

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Boundary

theorem blocked : activation model (run model (body false)) initial = ∅ :=
  Proofs.activation_cases false initial

theorem no_exit (b : Bool) (env : Env model []) (s : model.State) :
    run model (code b) env s = ∅ :=
  Proofs.no_exit b env s

theorem productive (b : Bool) :
    InfiniteTrace (backedge (activation model (run model (body b)))) initial ↔ b = true :=
  Proofs.productive b

/-- The same relational interpretation validates this equation even
though only the right-hand loop completes infinitely many restarts. -/
theorem finite_eq :
    (interpretation model).interp (lower (code false)) = (interpretation model).interp (lower (code true)) :=
  (satisfaction _ _ _).2 (funext fun env => funext fun s => (no_exit false env s).trans (no_exit true env s).symm)

end Silmaril.MLIRSSA.Ordered.Loops.Boundary
