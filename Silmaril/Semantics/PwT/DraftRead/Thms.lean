module

public import Silmaril.Semantics.PwT.DraftRead.Defs
public import Silmaril.Semantics.PwT.Denotation.Thms
import Silmaril.Proofs.Semantics.PwT.DraftRead

public section

namespace Silmaril.Semantics.PwT

/-! ## The finite universal quantifier and guarded cases -/

theorem DraftRead.holds_fallback (a : DraftRead) (p : Formula) (w : World) :
    (a.fallback p).Holds w ↔ ∀ z ∈ a.values, p.Holds (w.setReg a.r z) :=
  Proofs.Semantics.PwT.DraftRead.holds_fallback a p w

/-- Elimination of the draft binder ∀s. ψ[s/r] with a fresh ordinary
register s. All other free variables keep their original valuations. -/
theorem DraftRead.fallback_fresh (a : DraftRead) (p : Formula) (w : World)
    (s : Reg) (fresh : s ∉ p.usedRegs) :
    (a.fallback p).Holds w ↔ ∀ z ∈ a.values, (p.substReg a.r (.reg s)).Holds (w.setReg s z) :=
  Proofs.Semantics.PwT.DraftRead.fallback_fresh a p w s fresh

theorem DraftRead.holds_termination (a : DraftRead) (w : World) :
    a.termination.Holds w ↔ a.mode = .relaxed ∨ (a.Active w ∧ w.q a.x) :=
  Proofs.Semantics.PwT.DraftRead.holds_termination a w

theorem DraftRead.transform_eq_formula (a : DraftRead) (D : EventSet) [DecidablePred D] (p : Formula) :
    a.transform D p = a.formula D p :=
  Proofs.Semantics.PwT.DraftRead.transform_eq_formula a D p

/-- Exact R4 with κ(e) in the inner implication. No exclusivity,
coverage or event-register freshness assumption is needed. -/
theorem DraftRead.holds_transform (a : DraftRead) (D : EventSet) (p : Formula) (w : World) :
    (a.transform D p).Holds w ↔ ∀ z, a.Requires D w z → p.Holds (w.setReg a.r z) :=
  Proofs.Semantics.PwT.DraftRead.holds_transform a D p w

/-- On a finite-domain world, every postcondition evaluation stays in the domain. -/
theorem DraftRead.requires_inDomain (a : DraftRead) {D : EventSet} {w : World} {z : Value}
    (dom : a.InDomain w) (req : a.Requires D w z) : a.InDomain (w.setReg a.r z) :=
  Proofs.Semantics.PwT.DraftRead.requires_inDomain a dom req

theorem DraftRead.inactive (a : DraftRead) (D : EventSet) (p : Formula) (w : World)
    (none : ¬ a.Active w) : (a.transform D p).Holds w ↔ (a.fallback p).Holds w :=
  Proofs.Semantics.PwT.DraftRead.inactive a D p w none

/-! ## Laws and the exact disjunction obstruction -/

theorem DraftRead.conj (a : DraftRead) (D : EventSet) (p q : Formula) :
    (a.transform D (p.conj q)).Equiv ((a.transform D p).conj (a.transform D q)) :=
  Proofs.Semantics.PwT.DraftRead.conj a D p q

theorem DraftRead.mono (a : DraftRead) (D : EventSet) {p q : Formula} (h : p.Entails q) :
    (a.transform D p).Entails (a.transform D q) :=
  Proofs.Semantics.PwT.DraftRead.mono a D h

theorem DraftRead.index_mono (a : DraftRead) (C D : EventSet) (sub : ∀ e, C e → e ∈ a.events → D e)
    (p : Formula) : (a.transform C p).Entails (a.transform D p) :=
  Proofs.Semantics.PwT.DraftRead.index_mono a C D sub p

/-- M5a holds even where R4 fails disjunction. -/
theorem DraftRead.transform_true (a : DraftRead) (D : EventSet) : (a.transform D .tt).Tautology :=
  Proofs.Semantics.PwT.DraftRead.transform_true a D

/-- Two required values can be separated by equality to one of them
and its negation. Empty sets of required values preserve disjunction. -/
theorem DraftRead.disj_at_iff (a : DraftRead) (D : EventSet) (w : World) :
    (∀ p q, (a.transform D (p.disj q)).Holds w ↔
      (a.transform D p).Holds w ∨ (a.transform D q).Holds w) ↔
    ∀ u v, a.Requires D w u → a.Requires D w v → u = v :=
  Proofs.Semantics.PwT.DraftRead.disj_at_iff a D w

/-- Pointwise R1 suffices. At an uncovered world R4 requires both 0 and
1, for every D. This statement also applies just to in-domain worlds. -/
theorem DraftRead.disj_iff_active (a : DraftRead) (D : EventSet) (w : World)
    (unique : ∀ e ∈ a.events, ∀ f ∈ a.events, (a.guard e).Holds w → (a.guard f).Holds w → e = f) :
    (∀ p q, (a.transform D (p.disj q)).Holds w ↔
      (a.transform D p).Holds w ∨ (a.transform D q).Holds w) ↔ a.Active w :=
  Proofs.Semantics.PwT.DraftRead.disj_iff_active a D w unique

/-- Existing IsPT quantifies over all natural-valued worlds. Coverage
restricted to the finite domain alone does not give this instance. -/
theorem DraftRead.isPT_iff (a : DraftRead) (ex : Exclusive a.events a.guard) (D : EventSet) :
    IsPT (a.transform D) ↔ ∀ w, a.Active w :=
  Proofs.Semantics.PwT.DraftRead.isPT_iff a ex D

theorem DraftRead.isFamily_iff (a : DraftRead) (ex : Exclusive a.events a.guard) :
    IsFamily (· ∈ a.events) a.transform ↔ ∀ w, a.Active w :=
  Proofs.Semantics.PwT.DraftRead.isFamily_iff a ex

/-- X3 also holds for entailment restricted to the finite domain. -/
theorem DraftRead.mono_inDomain (a : DraftRead) (D : EventSet) {p q : Formula}
    (h : ∀ w, a.InDomain w → p.Holds w → q.Holds w) {w : World} (dom : a.InDomain w) :
    (a.transform D p).Holds w → (a.transform D q).Holds w :=
  Proofs.Semantics.PwT.DraftRead.mono_inDomain a D h dom

/-! ## Comparison with the fixed-location Coq rules -/

/-- For any single fallback register, agreement on every postcondition
is exactly activity at this world. R1 is unnecessary. -/
theorem DraftRead.agrees_readPT_iff (a : DraftRead) (D : EventSet) [DecidablePred D]
    (s : Reg) (w : World) :
    (∀ p, (a.transform D p).Holds w ↔ (readPT a.events a.r a.x a.value a.guard D s p).Holds w) ↔
      a.Active w :=
  Proofs.Semantics.PwT.DraftRead.agrees_readPT_iff a D s w

/-- A Coq READ forces coverage. Its R4 agrees even if event lists
differ in enumeration or multiplicity. No comparison of R3 is implied. -/
theorem DraftRead.coq_transform (a : DraftRead) {P : Model} {α : ThreadId}
    (rd : Read P α a.r a.mode a.x a.value a.guard) (same : ∀ e, e ∈ P.events ↔ e ∈ a.events)
    (D : EventSet) (p : Formula) : (P.transform D p).Equiv (a.transform D p) :=
  Proofs.Semantics.PwT.DraftRead.coq_transform a rd same D p

/-- An acquiring or SC Coq READ always terminates. Even in the finite
domain, the all-zero valuation with Q false separates R5. -/
theorem DraftRead.coq_termination_iff (a : DraftRead) {P : Model} {α : ThreadId}
    (rd : Read P α a.r a.mode a.x a.value a.guard) :
    (∀ w, a.InDomain w → (P.termination.Holds w ↔ a.termination.Holds w)) ↔ a.mode = .relaxed :=
  Proofs.Semantics.PwT.DraftRead.coq_termination_iff a rd

/-- Under global R1, a lawful family agreeing on all finite-domain
worlds exists exactly when those worlds are covered. A fixed-register
fallback gives one extension outside the domain. It need not be a Coq READ. -/
theorem DraftRead.finite_extension_iff (a : DraftRead) (ex : Exclusive a.events a.guard) :
    (∃ T : Family, IsFamily (· ∈ a.events) T ∧
      ∀ D p w, a.InDomain w → ((T D p).Holds w ↔ (a.transform D p).Holds w)) ↔
    ∀ w, a.InDomain w → a.Active w :=
  Proofs.Semantics.PwT.DraftRead.finite_extension_iff a ex

end Silmaril.Semantics.PwT
