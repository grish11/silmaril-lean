module

public import Silmaril.Semantics.PwT.Defs

/-!
# Draft READ at fixed locations

The Leaky Semicolon, artifact evaluation draft, §9.3 Def. 9.4
(`weakmemory/pwt` at `db71212434a3d661a882c150458b4337ed68589e`).
These are formula inputs and operations, without a pomset membership
or lawfulness assumption. The value domain follows §4.1.
-/

@[expose] public section

namespace Silmaril.Semantics.PwT

structure DraftRead where
  values : List Value
  zero : 0 ∈ values
  one : 1 ∈ values
  events : List Event
  r : Reg
  x : Loc
  mode : Mode
  readMode : mode = .relaxed ∨ mode = .acquire ∨ mode = .sc
  value : Event → Value
  inRange : ∀ e ∈ events, value e ∈ values
  guard : Event → Formula

namespace DraftRead

/-- Finite-domain interpretation inside the existing natural-valued worlds. -/
def InDomain (a : DraftRead) (w : World) : Prop :=
  (∀ x, w.loc x ∈ a.values) ∧ (∀ r, w.reg r ∈ a.values) ∧ ∀ e, w.ereg e ∈ a.values

def Active (a : DraftRead) (w : World) : Prop :=
  ∃ e ∈ a.events, (a.guard e).Holds w

/-- R3 on support and M3a off support. -/
def pre (a : DraftRead) (e : Event) : Formula :=
  if e ∈ a.events then (a.guard e).conj (.q a.x) else .ff

/-- The quantifier in R4 binds a fresh variable. Substitution of every
value in the domain eliminates the binder without capturing any free name. -/
def fallback (a : DraftRead) (p : Formula) : Formula :=
  Formula.conjList (a.values.map fun z => p.substReg a.r (.val z))

/-- R4. Under an active guard the inner premise κ(e) reduces to Qx.
The two event conjunctions are folded together, testing D at each name. -/
def formula (a : DraftRead) (D : EventSet) [DecidablePred D] (p : Formula) : Formula :=
  let cases := guarded a.events a.guard (fun e => readCase a.r a.x e (a.value e) (decide (D e))) p
  let absent := (Formula.disjList (a.events.map a.guard)).neg
  cases.conj (absent.impl (a.fallback p))

/-- Use the formula at any index, without asserting `IsFamily`. -/
noncomputable def transform (a : DraftRead) : Family := by
  classical
  exact fun D => a.formula D

/-- R5a for relaxed, R5b for acquire and SC. -/
def termination (a : DraftRead) : Formula :=
  if a.mode = .relaxed then .tt else Formula.disjList (a.events.map a.pre)

/-- Values at which R4 requires the postcondition in this world.
An active guard with a false inner implication contributes no value. -/
def Requires (a : DraftRead) (D : EventSet) (w : World) (z : Value) : Prop :=
  (∃ e ∈ a.events, (a.guard e).Holds w ∧ z = w.ereg e ∧
    ((a.pre e).Holds w → a.value e = z ∨ (¬ D e ∧ w.loc a.x = z))) ∨
  (¬ a.Active w ∧ z ∈ a.values)

end DraftRead
end Silmaril.Semantics.PwT
