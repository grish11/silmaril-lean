module

public import Silmaril.Semantics.PwT.SelectedCopy.Defs
public import Silmaril.Semantics.PwT.Sequence.Thms
import Silmaril.Proofs.Semantics.PwT.SelectedCopy

public section

namespace Silmaril.Semantics.PwT

/-! ## The unbound R4 formula at an active alternative -/

/-- Exclusivity, coverage and guard freshness characterize READ for this
candidate. Coverage implies nonemptiness, including for acquiring modes. -/
theorem readAlternatives_iff (es : List Event) (α : ThreadId) (r : Reg)
    (μ : Mode) (x : Loc) (v : Event → Value) (g : Event → Formula) :
    Read (readAlternatives es α r μ x v g) α r μ x v g ↔
      Exclusive es g ∧ (Formula.disjList (es.map g)).Tautology ∧ ∀ e, (g e).usedERegs = [] :=
  Proofs.Semantics.PwT.readAlternatives_iff es α r μ x v g

/-- Keep the actual index and the event register free. At an active guard
R1 eliminates the other alternatives and the fallback cannot apply. -/
theorem read_selected {P : Model} {α : ThreadId} {r : Reg} {μ : Mode} {x : Loc}
    {v : Event → Value} {g : Event → Formula} (rd : Read P α r μ x v g)
    (D : EventSet) (p : Formula) (w : World) {d : Event}
    (hd : d ∈ P.events) (active : (g d).Holds w) :
    (P.transform D p).Holds w ↔
      ((w.q x → v d = w.ereg d ∨ (¬ D d ∧ w.loc x = w.ereg d)) →
        p.Holds (w.setReg r (w.ereg d))) :=
  Proofs.Semantics.PwT.read_selected rd D p w hd active

/-- Lift the active-guard rule to all initialized worlds. The postcondition
must be invariant under updates to the listed read registers. -/
theorem read_afterInit_iff {P : Model} {α : ThreadId} {r : Reg} {μ : Mode} {x : Loc}
    {v : Event → Value} {g : Event → Formula} (rd : Read P α r μ x v g)
    (i : Value) (D : EventSet) (p : Formula)
    (invariant : ∀ d ∈ P.events, ∀ z, (p.substERegVal d z).Equiv p) :
    (∀ w, (P.transform D p).Holds (afterInit w x i)) ↔
      ∀ w d, d ∈ P.events → (g d).Holds (afterInit w x i) →
        ∀ z, v d = z ∨ (¬ D d ∧ i = z) → p.Holds ((afterInit w x i).setReg r z) :=
  Proofs.Semantics.PwT.read_afterInit_iff rd i D p invariant

/-- The nonzero test used by a Coq register conditional. This concerns
the transformed guard alone, without a branch membership claim. -/
theorem read_afterInit_nonzero {P : Model} {α : ThreadId} {r : Reg} {μ : Mode} {x : Loc}
    {v : Event → Value} {g : Event → Formula} (rd : Read P α r μ x v g)
    (i : Value) (D : EventSet) :
    (∀ w, (P.transform D (.neg (.eqEE (.reg r) (.val 0)))).Holds (afterInit w x i)) ↔
      ∀ d ∈ P.events, (∃ w, (g d).Holds (afterInit w x i)) → v d ≠ 0 ∧ (D d ∨ i ≠ 0) :=
  Proofs.Semantics.PwT.read_afterInit_nonzero rd i D

/-- A witness only unpacks the constructors of Denotes. -/
theorem copy_witness_iff (α : ThreadId) (r : Reg) (x y : Loc) (i : Value) (P : Model) :
    Nonempty (CopyWitness α r x y i P) ↔
      Denotes α (.seq (.write x .relaxed (.val i))
        (.seq (.read r x .relaxed) (.write y .relaxed (.reg r)))) P :=
  Proofs.Semantics.PwT.copy_witness_iff α r x y i P

/-! ## Projection and initialized worlds -/

variable {α : ThreadId} {r : Reg} {x y : Loc} {i : Value} {P : Model}

/-- Pointwise store precondition at an initialized world. The predecessor
test refers to the final model. No substitution by θ is performed. -/
theorem CopyWitness.store_pre (c : CopyWitness α r x y i P) (distinct : x ≠ y)
    (full : c.init.Complete) (w : World) {d e : Event} (hd : d ∈ c.load.events)
    (active : (c.guard d).Holds (afterInit w x i)) (he : e ∈ c.store.events) :
    (P.pre e).Holds w ↔
      (c.loaded d = w.ereg d ∨ (¬ P.dep d e ∧ i = w.ereg d) →
        (c.store.pre e).Holds ((afterInit w x i).setReg r (w.ereg d))) :=
  Proofs.Semantics.PwT.CopyWitness.store_pre c distinct full w hd active he

/-- R6 lets the guard stay active while the event register varies. W3
allows removal of that event-register update from the postcondition. -/
theorem CopyWitness.store_taut_iff (c : CopyWitness α r x y i P) (distinct : x ≠ y)
    (full : c.init.Complete) {e : Event} (he : e ∈ c.store.events) :
    (P.pre e).Tautology ↔ ∀ w d, d ∈ c.load.events → (c.guard d).Holds (afterInit w x i) →
      ∀ z, c.loaded d = z ∨ (¬ P.dep d e ∧ i = z) →
        (c.store.pre e).Holds ((afterInit w x i).setReg r z) :=
  Proofs.Semantics.PwT.CopyWitness.store_taut_iff c distinct full he

/-- An exact criterion for any derivation, including stronger preconditions
than the R3 and W3 lower bounds. Nonemptiness of the store comes from S5. -/
theorem CopyWitness.complete_iff (c : CopyWitness α r x y i P) (distinct : x ≠ y) :
    P.Complete ↔ c.init.Complete ∧ c.store.events ≠ [] ∧
      (∀ d ∈ c.load.events, ∀ w, (c.load.pre d).Holds (afterInit w x i)) ∧
      (∀ e ∈ c.store.events, ∀ w d, d ∈ c.load.events → (c.guard d).Holds (afterInit w x i) →
        ∀ z, c.loaded d = z ∨ (¬ P.dep d e ∧ i = z) →
          (c.store.pre e).Holds ((afterInit w x i).setReg r z)) :=
  Proofs.Semantics.PwT.CopyWitness.complete_iff c distinct

/-! ## Constraints on selectable alternatives -/

/-- Every selectable read must match every destination write. Without a
dependency the initializer value must match too. -/
theorem CopyWitness.selected_necessary (c : CopyWitness α r x y i P)
    (distinct : x ≠ y) (full : P.Complete) {d e : Event}
    (sel : c.Selectable d) (he : e ∈ c.store.events) :
    c.loaded d = c.stored e ∧ (P.dep d e ∨ i = c.stored e) :=
  Proofs.Semantics.PwT.CopyWitness.selected_necessary c distinct full sel he

/-- The value/edge test suffices if the initializer is complete, the
store is nonempty and the load and store use the weakest R3/W3 preconditions. -/
theorem CopyWitness.complete_iff_values (c : CopyWitness α r x y i P) (distinct : x ≠ y)
    (init : c.init.Complete) (nonempty : c.store.events ≠ [])
    (loads : ∀ d ∈ c.load.events, (c.load.pre d).Equiv (.q x))
    (stores : ∀ e ∈ c.store.events, (c.store.pre e).Equiv (.eqEE (.reg r) (.val (c.stored e)))) :
    P.Complete ↔ ∀ d, c.Selectable d → ∀ e ∈ c.store.events,
      c.loaded d = c.stored e ∧ (P.dep d e ∨ i = c.stored e) :=
  Proofs.Semantics.PwT.CopyWitness.complete_iff_values c distinct init nonempty loads stores

/-- W1 and completeness force one destination name. Multiplicity in
the support list is unconstrained. -/
theorem CopyWitness.unique_store (c : CopyWitness α r x y i P) (distinct : x ≠ y)
    (full : P.Complete) : ∃! e, e ∈ c.store.events :=
  Proofs.Semantics.PwT.CopyWitness.unique_store c distinct full

/-- At the level of result labels, an observed destination write needs
*some* matching read, with a dependency if its value differs from i. -/
theorem copy_observed (distinct : x ≠ y)
    (h : Denotes α (.seq (.write x .relaxed (.val i))
      (.seq (.read r x .relaxed) (.write y .relaxed (.reg r)))) P)
    (full : P.Complete) {e : Event} {v : Value} (he : e ∈ P.events)
    (label : P.label e = ⟨.store .plain .relaxed y v, α⟩) :
    ∃ d ∈ P.events, P.label d = ⟨.load false .relaxed x v, α⟩ ∧ (P.dep d e ∨ i = v) :=
  Proofs.Semantics.PwT.copy_observed distinct h full he label

end Silmaril.Semantics.PwT
