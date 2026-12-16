module

public import Silmaril.SSA.RARelease.Boundary.Thms
import Silmaril.Proofs.SSA.RARelease.Client

/-! Positive tests for the release comparison. -/

@[expose] public section

namespace SSA.RARelease.Examples

open Nom Traces
open RADKL.Boundary (old recent initial pair)

/-- With a single location, a first write can erase an unused acquire's
advance, even under the pinned exact order. -/
theorem one_key {V X : Type} [Nominal ℕ V] [Nominal ℕ X] [Finite V] [Finite X]
    (v : V) (ws : List (Fin 1 × V)) (x : X) :
    let p : Program 1 V X := .ret ⟨(0, v) :: ws, x⟩
    (raW ℕ V).Refines (compile (.ask 0 fun _ => p)) (compile p) (RADKL.compatible 1 V) :=
  Proofs.one_key v ws x

/-- Concrete traces can publish a new value at a local release. -/
theorem local_store : store 0 true ⟨old.view, [(initial, pair 0)], (recent 0).view⟩ () :=
  Proofs.local_store

/-- Both sides can continue with more acquire reads. -/
example (k : Bool → RADKL.Code 2 Bool Bool) :
    Incl (bind (concrete Boundary.acquireSend) (fun r => reads (k r)))
      (bind (concrete Boundary.send) (fun r => reads (k r))) :=
  Boundary.observable.1.bind (fun _ _ _ tr => tr)

end SSA.RARelease.Examples
