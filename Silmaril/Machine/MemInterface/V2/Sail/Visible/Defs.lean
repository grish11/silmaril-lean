module

public import Silmaril.Machine.MemInterface.V2.Sail.Control.Thms

/-!
# Sail executions observed at memory instructions

Use `sc_iff` or `tso_iff` with a control graph, for example
`While.program x86Interface` starting at a lowered byte program. The
control language guesses replies. The independent machine accepts exactly
the feasible instruction words. One can require the endpoint to be skip,
and separately require empty buffers, without changing the equivalence.

For TSO, `tso_execution_iff` gives an ordinary weak machine execution
when the instruction list is nonempty or the initial FIFOs are empty.
Otherwise even an empty word can propagate pending writes.

## Limits

The projection forgets timing and control steps. Arbitrary infinite executions
are compared at full tick granularity by `Control.Factors.infinite`.
At instruction granularity, use `sc_productive` or
`tso_productive`. There is no claim that every run produces infinitely many
instructions. Fairness, eventual drainage and a converse to the SC embedding
are outside the result. Aborts, RMWs and weak fences have no observation in
`Control.Observes`. No correspondence with a different WHILE evaluation
order, SPARC pomsets or a fork/join synchronization protocol is assumed.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Visible

open Control (Tick)
open Cslib (LTS)

variable {T E Q : Type}

/-- Hide private control and propagation. Memory events retain thread, address,
data (including returned bytes) and fences. -/
def events : List (Tick T E) → List E
  | [] => []
  | .silent _ :: zs => events zs
  | .env :: zs => events zs
  | .effect _ e :: zs => e :: events zs

/-- Endpoints and the visible word are fixed. The full schedule is existential. -/
def Runs (L : LTS Q (Tick T E)) (q : Q) (es : List E) (q' : Q) : Prop :=
  ∃ zs, L.MTr q zs q' ∧ events zs = es

/-- One instruction, with finite private or propagation steps on either side. -/
def instructions (L : LTS Q (Tick T E)) : LTS Q E :=
  ⟨fun q e q' => Runs L q [e] q'⟩

/-- A coherent full run partitioned into finite blocks, each containing
exactly one visible instruction. The strictly increasing cuts start at zero,
so every tick is covered. The states are sampled at block boundaries. -/
def Productive (L : LTS Q (Tick T E))
    (qs : Cslib.ωSequence Q) (es : Cslib.ωSequence E) : Prop :=
  ∃ xs zs, L.OmegaExecution xs zs ∧ ∃ cut : ℕ → ℕ, cut 0 = 0 ∧ StrictMono cut ∧
    (∀ i, xs (cut i) = qs i) ∧
    (∀ i, events (zs.extract (cut i) (cut (i + 1))) = [es i])

end Silmaril.Machine.MemInterface.V2.Sail.Visible
