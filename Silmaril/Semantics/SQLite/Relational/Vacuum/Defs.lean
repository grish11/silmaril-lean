module

/-! # Decoded snapshot VACUUM observation contract

Only the abstract denotation and observation bridge are included here. This
module has no concrete SQLite parser, pager, or executable dependency. -/

@[expose] public section

namespace Silmaril.SQLite.Relational.Vacuum

universe u v w

/-- Byte-to-byte implementation relation.  For SQLite files instantiate `B` with
bytes, paths-to-bytes snapshots, or a richer filesystem snapshot. -/
abbrev Rel (B : Type u) := B → B → Prop

/-- Observation contract for one decoded database domain.

* `schemaDataEquiv` is the logical schema/data observation.
* `implicitRowids` fixes the policy for SQLite rowids that are not explicitly in
  the user schema.
* `inputWithinLimits` and `outputWithinLimits` are optional host/profile bounds.
* `outputIntegrity` and `outputFits` keep well-formedness and representation-fit
  obligations separate from logical equivalence.
-/
structure Contract (Db : Type v) where
  schemaDataEquiv : Db → Db → Prop
  implicitRowids : Db → Db → Prop := fun _ _ => True
  inputWithinLimits : Db → Prop := fun _ => True
  outputWithinLimits : Db → Prop := fun _ => True
  outputIntegrity : Db → Prop := fun _ => True
  outputFits : Db → Prop := fun _ => True

namespace Contract

variable {Db : Type v}

/-- Decoded input/output databases satisfy the fixed VACUUM observation
contract. -/
def Accepts (contract : Contract Db) (input output : Db) : Prop :=
  contract.inputWithinLimits input ∧
    contract.outputWithinLimits output ∧
    contract.outputIntegrity output ∧
    contract.outputFits output ∧
    contract.schemaDataEquiv input output ∧
    contract.implicitRowids input output

end Contract

variable {B : Type u} {Db : Type v}

/-- The decoded-image relation induced by a database-level relation.  Failed
input or output denotations are outside the relation. -/
def ImageRel (denote : B → Option Db) (dbRel : Db → Db → Prop) : Rel B :=
  fun input output =>
    ∃ inputDb outputDb,
      denote input = some inputDb ∧ denote output = some outputDb ∧ dbRel inputDb outputDb

/-- Observational equivalence under the fixed contract, including limits and
output well-formedness obligations chosen in that contract. -/
def ObsEquiv (contract : Contract Db) : Db → Db → Prop :=
  contract.Accepts

/-- The largest relation that is sound for this denotation and contract.  This
is the top of the sound-relation lattice, not the unconstrained universal
relation on byte snapshots. -/
def TopSound (contract : Contract Db) (denote : B → Option Db) : Rel B :=
  ImageRel denote contract.Accepts

/-- A conditional bridge from a byte-level observation (for example an
integrated read-only `observe` operation) to this decoded-relation lattice.
This is intentionally generic and does not import any concrete operation
profile: callers provide the observation function and a proof that equal or
related observations imply the chosen `Contract` on decoded databases. -/
structure ObservationBridge (contract : Contract Db) (denote : B → Option Db)
    {Obs : Type w} (observe : B → Option Obs) (obsRel : Obs → Obs → Prop) where
  decode : Obs → Db
  denotation : ∀ ⦃bytes obs⦄, observe bytes = some obs → denote bytes = some (decode obs)
  soundObservation : ∀ ⦃inputObs outputObs⦄,
    obsRel inputObs outputObs → contract.Accepts (decode inputObs) (decode outputObs)

end Silmaril.SQLite.Relational.Vacuum
