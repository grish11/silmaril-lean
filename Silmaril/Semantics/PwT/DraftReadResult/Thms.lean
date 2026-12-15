module

public import Silmaril.Semantics.PwT.DraftReadResult.Defs
public import Silmaril.Semantics.PwT.DraftRead.Thms
import Silmaril.Proofs.Semantics.PwT.DraftReadResult

public section

namespace Silmaril.Semantics.PwT

variable {a : DraftRead} {α : ThreadId} {P : Model}

/-! ## Ordinary pomset and fixed-location clauses -/

/-- The bijection preserves names, load labels and the entire strict order. -/
theorem DraftRead.Clauses.projection (h : a.Clauses α P) :
    ∃ i : Occurrence a.events ≃ P.core.E,
      (∀ e, i e = P.index ⟨e.val, (h.events e.val).mpr e.property⟩) ∧
      (∀ e, P.core.label (i e) = ⟨.load false a.mode a.x (a.value e.val), α⟩) ∧
      (∀ d e, P.core.lt (i d) (i e) ↔ P.dep d.val e.val) :=
  Proofs.Semantics.PwT.DraftRead.Clauses.projection h

theorem DraftRead.named_dep (a : DraftRead) (α : ThreadId) (edge : Event → Event → Prop)
    (irr : ∀ e, ¬ edge e e) (trans : ∀ {d e f}, edge d e → edge e f → edge d f) (d e : Event) :
    (a.named α edge irr trans).dep d e ↔ d ∈ a.events ∧ e ∈ a.events ∧ edge d e :=
  Proofs.Semantics.PwT.DraftRead.named_dep a α edge irr trans d e

theorem DraftRead.clauses_named_iff (a : DraftRead) (α : ThreadId) (edge : Event → Event → Prop)
    (irr : ∀ e, ¬ edge e e) (trans : ∀ {d e f}, edge d e → edge e f → edge d f) :
    a.Clauses α (a.named α edge irr trans) ↔
      a.ExclusiveOn ∧ ∀ e ∈ a.events, (a.guard e).usedERegs = [] :=
  Proofs.Semantics.PwT.DraftRead.clauses_named_iff a α edge irr trans

/-- R4 stated with the result's own κ and support. An active guard
whose inner premise fails contributes no test of the postcondition. -/
theorem DraftRead.Clauses.holds_transform (h : a.Clauses α P) (D : EventSet) (p : Formula)
    {w : World} (dom : a.InDomain w) :
    (P.transform D p).Holds w ↔
      (∀ e ∈ P.events, (a.guard e).Holds w →
        ((P.pre e).Holds w → a.value e = w.ereg e ∨ (¬ D e ∧ w.loc a.x = w.ereg e)) →
        p.Holds (w.setReg a.r (w.ereg e))) ∧
      (¬ a.Active w → ∀ z ∈ a.values, p.Holds (w.setReg a.r z)) :=
  Proofs.Semantics.PwT.DraftRead.Clauses.holds_transform h D p dom

/-- R5b uses the disjunction of the result's own preconditions. -/
theorem DraftRead.Clauses.holds_termination (h : a.Clauses α P) {w : World} (dom : a.InDomain w) :
    P.termination.Holds w ↔ a.mode = .relaxed ∨ P.enabled.Holds w :=
  Proofs.Semantics.PwT.DraftRead.Clauses.holds_termination h dom

/-! ## Defs. 4.2–4.4 over the finite domain -/

theorem DraftRead.Clauses.conj (h : a.Clauses α P) (D : EventSet) (p q : Formula) :
    a.EquivOn (P.transform D (p.conj q)) ((P.transform D p).conj (P.transform D q)) :=
  Proofs.Semantics.PwT.DraftRead.Clauses.conj h D p q

theorem DraftRead.Clauses.mono (h : a.Clauses α P) (D : EventSet) {p q : Formula}
    (ent : ∀ w, a.InDomain w → p.Holds w → q.Holds w) {w : World} (dom : a.InDomain w) :
    (P.transform D p).Holds w → (P.transform D q).Holds w :=
  Proofs.Semantics.PwT.DraftRead.Clauses.mono h D ent dom

theorem DraftRead.Clauses.index_mono (h : a.Clauses α P) (C D : EventSet)
    (sub : ∀ e, C e → P.support e → D e) (p : Formula) {w : World} (dom : a.InDomain w) :
    (P.transform C p).Holds w → (P.transform D p).Holds w :=
  Proofs.Semantics.PwT.DraftRead.Clauses.index_mono h C D sub p dom

/-- Stronger than M5a for every dependency index. -/
theorem DraftRead.Clauses.transform_true (h : a.Clauses α P) (D : EventSet)
    {w : World} (dom : a.InDomain w) : (P.transform D .tt).Holds w :=
  Proofs.Semantics.PwT.DraftRead.Clauses.transform_true h D dom

/-- X2 is exactly the remaining coverage obligation. -/
theorem DraftRead.Clauses.result_iff (h : a.Clauses α P) :
    a.Result α P ↔ ∀ w, a.InDomain w → a.Active w :=
  Proofs.Semantics.PwT.DraftRead.Clauses.result_iff h

/-- With global R1 the existing lawful adapter represents a result on
the domain. This says nothing about P.transform on other worlds. -/
theorem DraftRead.Clauses.extension_iff (h : a.Clauses α P) (ex : Exclusive a.events a.guard) :
    (∃ T : Family, IsFamily P.support T ∧
      ∀ D p, a.EquivOn (T D p) (P.transform D p)) ↔ a.Result α P :=
  Proofs.Semantics.PwT.DraftRead.Clauses.extension_iff h ex

/-! ## Coq READ and the two conventions outside the event set -/

/-- For a Coq derivation with matching witnesses, these are precisely
the extra conditions after imposing M3a. No order or label changes. -/
theorem DraftRead.of_coq_iff (rd : Read P α a.r a.mode a.x a.value a.guard)
    (same : ∀ e, e ∈ P.events ↔ e ∈ a.events) :
    a.Result α (DraftRead.withOutside P .ff) ↔ a.mode = .relaxed ∧
      ∀ e ∈ P.events, a.EquivOn (P.pre e) (a.pre e) :=
  Proofs.Semantics.PwT.DraftRead.of_coq_iff rd same

/-- For the canonical formulas, a Coq derivation with the same
witnesses needs global R1, coverage and R6, and empty supported order. -/
theorem DraftRead.named_coq_iff (a : DraftRead) (α : ThreadId) (edge : Event → Event → Prop)
    (irr : ∀ e, ¬ edge e e) (trans : ∀ {d e f}, edge d e → edge e f → edge d f) :
    Read (DraftRead.withOutside (a.named α edge irr trans) .tt) α a.r a.mode a.x a.value a.guard ↔
      a.mode = .relaxed ∧ Exclusive a.events a.guard ∧ (∀ w, a.Active w) ∧
      (∀ e, (a.guard e).usedERegs = []) ∧ (∀ d ∈ a.events, ∀ e ∈ a.events, ¬ edge d e) :=
  Proofs.Semantics.PwT.DraftRead.named_coq_iff a α edge irr trans

/-- Even changing the Coq value and guard witnesses cannot fix R5. -/
theorem DraftRead.Clauses.nonrelaxed (h : a.Clauses α P) (nonrel : a.mode ≠ .relaxed) :
    ¬ Denotes α (.read a.r a.x a.mode) (DraftRead.withOutside P .tt) :=
  Proofs.Semantics.PwT.DraftRead.Clauses.nonrelaxed h nonrel

end Silmaril.Semantics.PwT
