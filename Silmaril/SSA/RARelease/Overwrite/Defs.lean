module

public import Silmaril.SSA.RARelease.Sequence.Thms

/-!
# Write-write elimination in the two RA models

Neel Krishnaswami, *ssa-v2*, §9.5(a–c,g). We use the **compositional**
abstract semantics of Dvir, Kammar and Lahav (ESOP 2024, full version,
§§6.3, 6.6). All ten rules apply at each primitive and sequencing point.
-/

@[expose] public section

namespace SSA.RARelease.Overwrite

open RADKL Traces

variable {n : ℕ} {V X Y : Type}

/-- Union of the seven generating and concrete rules with the three
abstract rules in DKL Table 1. -/
def All (s t : Trace n V) : Prop := Rule s t ∨ AbstractStep s t

/-- Fully close the primitive. Its existing concrete closure is redundant. -/
noncomputable def write (i : Fin n) (v : V) : Traces.Beh n V Unit :=
  Traces.Close All (store i v)

/-- Compositional abstract sequencing. -/
def seq (P : Traces.Beh n V X) (K : X → Traces.Beh n V Y) : Traces.Beh n V Y :=
  Traces.Close All (Traces.bind P K)

/-- The specification publishes both messages. -/
noncomputable def twice (i : Fin n) (v w : V) : Traces.Beh n V Unit :=
  seq (write i v) fun _ => write i w

/-- Count only messages added inside the transitions. -/
def localCount (t : Trace n V) : ℕ :=
  (t.steps.map fun u => u.2.card - u.1.card).sum

end SSA.RARelease.Overwrite
