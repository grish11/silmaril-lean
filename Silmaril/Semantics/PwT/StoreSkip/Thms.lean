module

public import Silmaril.Semantics.PwT.StoreSkip.Defs
public import Silmaril.Semantics.PwT.ConditionalCopy.Thms
import Silmaril.Proofs.Semantics.PwT.StoreSkip

public section

namespace Silmaril.Semantics.PwT

/-! ## The skip arm -/

/-- I3 retains the guard at each event of A. I5 permits termination
on the skip path regardless of A's termination. -/
theorem Branch.skip_right {T A B : Model} {g : Formula} (br : Branch T A B g) (sk : Skip B) :
    (∀ e, e ∈ T.events ↔ e ∈ A.events) ∧
    (∀ e ∈ A.events, (T.pre e).Equiv (g.conj (A.pre e))) ∧
    (∀ w, T.termination.Holds w ↔ (g.Holds w → A.termination.Holds w)) :=
  Proofs.Semantics.PwT.Branch.skip_right br sk

/-- The untaken store leaves the postcondition unchanged. The taken
arm retains its full transformer even if its event list is empty. -/
theorem Branch.transform_skip {T A B : Model} {g : Formula} (br : Branch T A B g)
    (sk : Skip B) (D : EventSet) (p : Formula) :
    (T.transform D p).Equiv ((g.conj (A.transform D p)).disj (g.neg.conj p)) :=
  Proofs.Semantics.PwT.Branch.transform_skip br sk D p

theorem storeSkip_iff (α : ThreadId) (r : Reg) (x y : Loc) (i k : Value) (P : Model) :
    Denotes α (storeSkip r x y i k) P ↔
      Nonempty (StoreSkip α r x y i k (.neg (.eqEE (.reg r) (.val 0))) P) :=
  Proofs.Semantics.PwT.storeSkip_iff α r x y i k P

variable {α : ThreadId} {r : Reg} {x y : Loc} {i k : Value} {g : Formula} {P : Model}

/-- Coq's `write_sat` forces the literal value even in an incomplete derivation. At
distinct locations only the conditional store can have this label. -/
theorem StoreSkip.destination (h : StoreSkip α r x y i k g P) (distinct : x ≠ y) (e : Event) (v : Value) :
    e ∈ P.events ∧ P.label e = ⟨.store .plain .relaxed y v, α⟩ ↔ e ∈ h.store.events ∧ v = k :=
  Proofs.Semantics.PwT.StoreSkip.destination h distinct e v

/-- Exact for arbitrary read and write preconditions. An empty WRITE
forces the guard false at the loaded value only. No initializer test
is imposed by S5, whose index includes all the read names. -/
theorem StoreSkip.complete_iff (h : StoreSkip α r x y i k g P)
    (distinct : x ≠ y) (fresh : g.usedERegs = []) :
    P.Complete ↔ h.init.Complete ∧
      (∀ d ∈ h.load.events, ∀ w, (h.load.pre d).Holds (afterInit w x i)) ∧
      (∀ e ∈ h.store.events, ∀ w d, d ∈ h.load.events → (h.guard d).Holds (afterInit w x i) →
        ∀ z, h.loaded d = z ∨ (¬ P.dep d e ∧ i = z) →
          (g.conj (h.store.pre e)).Holds ((afterInit w x i).setReg r z)) ∧
      (h.store.events = [] → ∀ w d, d ∈ h.load.events → (h.guard d).Holds (afterInit w x i) →
        ¬ g.Holds ((afterInit w x i).setReg r (h.loaded d))) :=
  Proofs.Semantics.PwT.StoreSkip.complete_iff h distinct fresh

/-- A complete result has at most one destination name, counting
repetitions as the same event. -/
theorem StoreSkip.atMostOne (h : StoreSkip α r x y i k g P)
    (distinct : x ≠ y) (fresh : g.usedERegs = []) (full : P.Complete) : AtMostOne h.store :=
  Proofs.Semantics.PwT.StoreSkip.atMostOne h distinct fresh full

/-- All selectable names must agree on which arm is taken. A missing
edge to a present write requires the initializer to take the store arm. -/
theorem StoreSkip.selected (h : StoreSkip α r x y i k g P) (distinct : x ≠ y)
    (fresh : g.usedERegs = []) (test : Value → Prop) (guard : ∀ w, g.Holds w ↔ test (w.reg r))
    (full : P.Complete) {d : Event} (sel : h.Selectable d) :
    (test (h.loaded d) ↔ h.store.events ≠ []) ∧ ∀ e ∈ h.store.events, P.dep d e ∨ test i :=
  Proofs.Semantics.PwT.StoreSkip.selected h distinct fresh test guard full sel

/-- With a complete initializer and weakest on-support R3/W3, the
selectability and edge conditions also suffice. -/
theorem StoreSkip.complete_iff_test (h : StoreSkip α r x y i k g P) (distinct : x ≠ y)
    (fresh : g.usedERegs = []) (test : Value → Prop) (guard : ∀ w, g.Holds w ↔ test (w.reg r))
    (init : h.init.Complete) (loads : ∀ d ∈ h.load.events, (h.load.pre d).Equiv (.q x))
    (stores : ∀ e ∈ h.store.events, (h.store.pre e).Tautology) :
    P.Complete ↔ ∀ d, h.Selectable d →
      (test (h.loaded d) ↔ h.store.events ≠ []) ∧ ∀ e ∈ h.store.events, P.dep d e ∨ test i :=
  Proofs.Semantics.PwT.StoreSkip.complete_iff_test h distinct fresh test guard init loads stores

/-! ## Full one-read observations -/

/-- Formula-level result for a register test, using Coq READ/SEQ even
when the guard itself is outside the statement syntax. -/
theorem Copy.storeSkip_guard_iff (c : Copy) (i : Value) (edge : Option Bool) (distinct : c.src ≠ c.dst)
    (g : Formula) (fresh : g.usedERegs = []) (test : Value → Prop)
    (guard : ∀ w, g.Holds w ↔ test (w.reg c.reg)) :
    (∃ (P : Model) (d : Event), Nonempty (StoreSkip c.thread c.reg c.src c.dst i c.stored g P) ∧
      P.Complete ∧ c.StoreOutcome P d edge) ↔
      (test c.loaded ↔ edge.isSome) ∧ (edge = some false → test i) :=
  Proofs.Semantics.PwT.Copy.storeSkip_guard_iff c i edge distinct g fresh test guard

/-- For the Coq statement, absence requires a zero load. A present
write needs a nonzero load, and needs the edge if the initializer is zero. -/
theorem Copy.storeSkip_possible_iff (c : Copy) (i : Value) (edge : Option Bool) (distinct : c.src ≠ c.dst) :
    (∃ (P : Model) (d : Event), Denotes c.thread (storeSkip c.reg c.src c.dst i c.stored) P ∧
      P.Complete ∧ c.StoreOutcome P d edge) ↔
      (c.loaded ≠ 0 ↔ edge.isSome) ∧ (edge = some false → i ≠ 0) :=
  Proofs.Semantics.PwT.Copy.storeSkip_possible_iff c i edge distinct

/-- §4.6's equality-to-one test as a formula under the same Coq rules. -/
theorem Copy.storeSkip_eq_one_iff (c : Copy) (i : Value) (edge : Option Bool) (distinct : c.src ≠ c.dst) :
    (∃ (P : Model) (d : Event), Nonempty (StoreSkip c.thread c.reg c.src c.dst i c.stored
      (.eqEE (.reg c.reg) (.val 1)) P) ∧ P.Complete ∧ c.StoreOutcome P d edge) ↔
      (c.loaded = 1 ↔ edge.isSome) ∧ (edge = some false → i = 1) :=
  Proofs.Semantics.PwT.Copy.storeSkip_eq_one_iff c i edge distinct

end Silmaril.Semantics.PwT
