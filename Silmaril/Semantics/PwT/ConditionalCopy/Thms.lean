module

public import Silmaril.Semantics.PwT.ConditionalCopy.Defs
public import Silmaril.Semantics.PwT.SelectedCopy.Thms
public import Silmaril.Semantics.PwT.Copy.Thms
import Silmaril.Proofs.Semantics.PwT.ConditionalCopy

public section

namespace Silmaril.Semantics.PwT

/-! ## Conditional rule -/

/-- On the union, missing arms contribute false even though preconditions
outside a model's support are true. -/
theorem Branch.pre_on {P A B : Model} {g : Formula} (h : Branch P A B g)
    {e : Event} (he : e ∈ P.events) (w : World) :
    (P.pre e).Holds w ↔
      (g.Holds w ∧ e ∈ A.events ∧ (A.pre e).Holds w) ∨
      (¬ g.Holds w ∧ e ∈ B.events ∧ (B.pre e).Holds w) :=
  Proofs.Semantics.PwT.Branch.pre_on h he w

/-- For a guard without event registers I3–I5 are well formed on any
compatible carrier. No disjointness or chosen cross order is required. -/
theorem buildBranch_iff {P A B : Model} (a : A.WF) (b : B.WF)
    {g : Formula} (fresh : g.usedERegs = []) :
    Branch (buildBranch P A B g) A B g ↔ Union P A B ∧ LabelUnion P A B :=
  Proofs.Semantics.PwT.buildBranch_iff a b fresh

/-! ## Two relaxed writes -/

theorem conditionalCopy_iff (α : ThreadId) (r : Reg) (x y : Loc) (i k : Value) (P : Model) :
    Denotes α (conditionalCopy r x y i k) P ↔
      Nonempty (ConditionalCopy α r x y i k (.neg (.eqEE (.reg r) (.val 0))) P) :=
  Proofs.Semantics.PwT.conditionalCopy_iff α r x y i k P

variable {α : ThreadId} {r : Reg} {x y : Loc} {i k : Value} {g : Formula} {P : Model}

/-- W3 in each arm (or true preconditions for skip) and guard freshness
suffice for invariance of the entire I3 formula. -/
theorem Branch.pre_invariant {T A B : Model} (br : Branch T A B g) (fresh : g.usedERegs = [])
    {e : Event} (he : e ∈ T.events) (d : Event) (z : Value)
    (left : ((A.pre e).substERegVal d z).Equiv (A.pre e))
    (right : ((B.pre e).substERegVal d z).Equiv (B.pre e)) :
    ((T.pre e).substERegVal d z).Equiv (T.pre e) :=
  Proofs.Semantics.PwT.Branch.pre_invariant br fresh he d z left right

/-- I5 and W5 terminate exactly when some I3 precondition holds.
This uses two WRITE arms, including possibly empty ones. -/
theorem ConditionalCopy.termination (c : ConditionalCopy α r x y i k g P) (w : World) :
    c.stores.termination.Holds w ↔ ∃ e ∈ c.stores.events, (c.stores.pre e).Holds w :=
  Proofs.Semantics.PwT.ConditionalCopy.termination c w

/-- Shared S3/S5 calculation for an initialized relaxed read and a
suffix labelled entirely by relaxed stores to y. The suffix may be empty.
S5 uses full support and leaves the read's event register free. -/
theorem initialized_stores_complete_iff {I R T L : Model} {initial loaded : Event → Value}
    {guards : Event → Formula} (wi : Write I α x (.val i) .relaxed initial)
    (rd : Read R α r .relaxed x loaded guards) (inner : Seq L R T) (outer : Seq P I L)
    (distinct : x ≠ y)
    (labels : ∀ e ∈ T.events, ∃ v, T.label e = ⟨.store .plain .relaxed y v, α⟩)
    (inv : ∀ e ∈ T.events, ∀ d ∈ R.events, ∀ z, ((T.pre e).substERegVal d z).Equiv (T.pre e)) :
    P.Complete ↔ I.Complete ∧
      (∀ w d, d ∈ R.events → (guards d).Holds (afterInit w x i) → loaded d = w.ereg d →
        T.termination.Holds ((afterInit w x i).setReg r (w.ereg d))) ∧
      (∀ d ∈ R.events, ∀ w, (R.pre d).Holds (afterInit w x i)) ∧
      (∀ e ∈ T.events, ∀ w d, d ∈ R.events → (guards d).Holds (afterInit w x i) →
        ∀ z, loaded d = z ∨ (¬ P.dep d e ∧ i = z) →
          (T.pre e).Holds ((afterInit w x i).setReg r z)) :=
  Proofs.Semantics.PwT.initialized_stores_complete_iff wi rd inner outer distinct labels inv

/-- Exact even for stronger R3/W3 preconditions. Use the entire I3
formula at the loaded value and, for a missing edge, at the initializer.
S5 at full support additionally requires a nonempty union. -/
theorem ConditionalCopy.complete_iff (c : ConditionalCopy α r x y i k g P)
    (distinct : x ≠ y) (fresh : g.usedERegs = []) :
    P.Complete ↔ c.init.Complete ∧ c.stores.events ≠ [] ∧
      (∀ d ∈ c.load.events, ∀ w, (c.load.pre d).Holds (afterInit w x i)) ∧
      (∀ e ∈ c.stores.events, ∀ w d, d ∈ c.load.events → (c.guard d).Holds (afterInit w x i) →
        ∀ z, c.loaded d = z ∨ (¬ P.dep d e ∧ i = z) →
          (c.stores.pre e).Holds ((afterInit w x i).setReg r z)) :=
  Proofs.Semantics.PwT.ConditionalCopy.complete_iff c distinct fresh

/-- W1 on the selected arm forces a unique destination name in the
whole union. Repetitions of the name in the lists are allowed. -/
theorem ConditionalCopy.unique_store (c : ConditionalCopy α r x y i k g P)
    (distinct : x ≠ y) (fresh : g.usedERegs = []) (full : P.Complete) :
    ∃! e, e ∈ c.stores.events :=
  Proofs.Semantics.PwT.ConditionalCopy.unique_store c distinct fresh full

/-! ## Guards determined by the loaded register -/

/-- Each selectable name must match the taken arm. Without an edge, the
same write name must also match the arm taken at i, possibly the other arm. -/
theorem ConditionalCopy.selected_necessary (c : ConditionalCopy α r x y i k g P)
    (distinct : x ≠ y) (fresh : g.usedERegs = []) (test : Value → Prop)
    (guard : ∀ w, g.Holds w ↔ test (w.reg r)) (full : P.Complete)
    {d e : Event} (sel : c.Selectable d) (he : e ∈ c.stores.events) :
    c.Matches test e (c.loaded d) ∧ (P.dep d e ∨ c.Matches test e i) :=
  Proofs.Semantics.PwT.ConditionalCopy.selected_necessary c distinct fresh test guard full sel he

/-- With weakest R3/W3 preconditions this test is sufficient too.
Neither arm is required to be nonempty separately. -/
theorem ConditionalCopy.complete_iff_values (c : ConditionalCopy α r x y i k g P)
    (distinct : x ≠ y) (fresh : g.usedERegs = []) (test : Value → Prop)
    (guard : ∀ w, g.Holds w ↔ test (w.reg r)) (init : c.init.Complete)
    (loads : ∀ d ∈ c.load.events, (c.load.pre d).Equiv (.q x))
    (copies : ∀ e ∈ c.yes.events, (c.yes.pre e).Equiv (.eqEE (.reg r) (.val (c.copied e))))
    (literals : ∀ e ∈ c.no.events, (c.no.pre e).Equiv (.eqEE (.val k) (.val (c.literal e)))) :
    P.Complete ↔ c.stores.events ≠ [] ∧ ∀ d, c.Selectable d → ∀ e ∈ c.stores.events,
      c.Matches test e (c.loaded d) ∧ (P.dep d e ∨ c.Matches test e i) :=
  Proofs.Semantics.PwT.ConditionalCopy.complete_iff_values c distinct fresh test guard init loads copies literals

/-- A result-label exclusion for the Coq statement. Picking a specific
read name from this conclusion requires uniqueness or a selectability proof. -/
theorem conditionalCopy_observed (distinct : x ≠ y)
    (h : Denotes α (conditionalCopy r x y i k) P) (full : P.Complete)
    {e : Event} {v : Value} (he : e ∈ P.events) (lab : P.label e = ⟨.store .plain .relaxed y v, α⟩) :
    ∃ d ∈ P.events, ∃ u, P.label d = ⟨.load false .relaxed x u, α⟩ ∧
      (if u = 0 then k else u) = v ∧ (P.dep d e ∨ (if i = 0 then k else i) = v) :=
  Proofs.Semantics.PwT.conditionalCopy_observed distinct h full he lab

/-! ## Realizing the one-read observation -/

/-- Exact existence for a single observed read name and the Coq register
conditional. The edge flag refers only to this read and destination write. -/
theorem Copy.conditional_possible_iff (c : Copy) (i k : Value) (b : Bool) (distinct : c.src ≠ c.dst) :
    (∃ (P : Model) (d e : Event), Denotes c.thread (conditionalCopy c.reg c.src c.dst i k) P ∧
      P.Complete ∧ c.Observes P d e ∧ (P.dep d e ↔ b = true)) ↔
      (if c.loaded = 0 then k else c.loaded) = c.stored ∧
        (b = true ∨ (if i = 0 then k else i) = c.stored) :=
  Proofs.Semantics.PwT.Copy.conditional_possible_iff c i k b distinct

/-- §4.6's equality-to-one guard at the formula level, under Coq's
READ/WRITE/SEQ rules. Name 2 coalesces for any read or initializer value. -/
theorem Copy.eq_one_coalesces (c : Copy) (i : Value) (distinct : c.src ≠ c.dst) (one : c.stored = 1) :
    ∃ P, ∃ h : ConditionalCopy c.thread c.reg c.src c.dst i 1 (.eqEE (.reg c.reg) (.val 1)) P,
      P.Complete ∧ c.Observes P 1 2 ∧ ¬ P.dep 1 2 ∧ 2 ∈ h.yes.events ∧ 2 ∈ h.no.events :=
  Proofs.Semantics.PwT.Copy.eq_one_coalesces c i distinct one

/-- The concrete §4.6 branch can itself be the complete literal-write
model, including its transformer at every index and its termination. -/
theorem Copy.eq_one_branch (c : Copy) (one : c.stored = 1) :
    Branch (literalWrites [2] c.thread c.dst 1) c.store (literalWrites [2] c.thread c.dst 1)
      (.eqEE (.reg c.reg) (.val 1)) :=
  Proofs.Semantics.PwT.Copy.eq_one_branch c one

end Silmaril.Semantics.PwT
