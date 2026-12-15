module

public import Silmaril.Semantics.PwT.DraftReadResult.Defs
public import Silmaril.Semantics.PwT.DraftRead.Thms

public section

namespace Silmaril.Proofs.Semantics.PwT
open Silmaril.Semantics Silmaril.Semantics.PwT

variable {a : DraftRead} {α : ThreadId} {P : Model}

/-! ## Ordinary pomset and fixed-location clauses -/

/-- The bijection preserves names, load labels and the entire strict order. -/
theorem DraftRead.Clauses.projection (h : a.Clauses α P) :
    ∃ i : Occurrence a.events ≃ P.core.E,
      (∀ e, i e = P.index ⟨e.val, (h.events e.val).mpr e.property⟩) ∧
      (∀ e, P.core.label (i e) = ⟨.load false a.mode a.x (a.value e.val), α⟩) ∧
      (∀ d e, P.core.lt (i d) (i e) ↔ P.dep d.val e.val) := by
  let names : Occurrence a.events ≃ Occurrence P.events :=
    { toFun := fun e => ⟨e.val, (h.events e.val).mpr e.property⟩
      invFun := fun e => ⟨e.val, (h.events e.val).mp e.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨names.trans P.index, fun _ => rfl, ?_, ?_⟩
  · exact fun e => (label_on P (names e)).symm.trans (h.label _ (names e).property)
  · exact fun d e => (dep_on P (names d) (names e)).symm

theorem DraftRead.named_dep (a : DraftRead) (α : ThreadId) (edge : Event → Event → Prop)
    (irr : ∀ e, ¬ edge e e) (trans : ∀ {d e f}, edge d e → edge e f → edge d f) (d e : Event) :
    (a.named α edge irr trans).dep d e ↔ d ∈ a.events ∧ e ∈ a.events ∧ edge d e :=
  ofNamed_dep _ _ _ _ _ _ _ _ d e

theorem DraftRead.clauses_named_iff (a : DraftRead) (α : ThreadId) (edge : Event → Event → Prop)
    (irr : ∀ e, ¬ edge e e) (trans : ∀ {d e f}, edge d e → edge e f → edge d f) :
    a.Clauses α (a.named α edge irr trans) ↔
      a.ExclusiveOn ∧ ∀ e ∈ a.events, (a.guard e).usedERegs = [] := by
  constructor
  · exact fun h => ⟨h.exclusive, h.fresh⟩
  · rintro ⟨ex, fresh⟩
    refine ⟨fun _ => Iff.rfl, ex, ?_, fun _ _ _ _ => Iff.rfl, ?_,
      fun _ _ _ _ => Iff.rfl, fun _ _ => Iff.rfl, fresh⟩
    · intro e he
      change e ∈ a.events at he
      rw [DraftRead.named, ofNamed_label, ite_eq_left he]
    · intro e he
      change e ∉ a.events at he
      exact ite_eq_right he

/-- R4 stated with the result's own κ and support. An active guard
whose inner premise fails contributes no test of the postcondition. -/
theorem DraftRead.Clauses.holds_transform (h : a.Clauses α P) (D : EventSet) (p : Formula)
    {w : World} (dom : a.InDomain w) :
    (P.transform D p).Holds w ↔
      (∀ e ∈ P.events, (a.guard e).Holds w →
        ((P.pre e).Holds w → a.value e = w.ereg e ∨ (¬ D e ∧ w.loc a.x = w.ereg e)) →
        p.Holds (w.setReg a.r (w.ereg e))) ∧
      (¬ a.Active w → ∀ z ∈ a.values, p.Holds (w.setReg a.r z)) := by
  rw [h.transform D p w dom, DraftRead.holds_transform]
  constructor
  · intro all
    refine ⟨?_, fun none z hz => all z (.inr ⟨none, hz⟩)⟩
    intro e he hg premise
    rw [h.pre e he w dom] at premise
    exact all _ (.inl ⟨e, (h.events e).mp he, hg, rfl, premise⟩)
  · rintro ⟨cases, absent⟩ z (⟨e, he, hg, rfl, premise⟩ | ⟨none, hz⟩)
    · have mem := (h.events e).mpr he
      rw [← h.pre e mem w dom] at premise
      exact cases e mem hg premise
    · exact absent none z hz

/-- R5b uses the disjunction of the result's own preconditions. -/
theorem DraftRead.Clauses.holds_termination (h : a.Clauses α P) {w : World} (dom : a.InDomain w) :
    P.termination.Holds w ↔ a.mode = .relaxed ∨ P.enabled.Holds w := by
  rw [h.termination w dom]
  by_cases rel : a.mode = .relaxed
  · simp [DraftRead.termination, rel]
  simp only [DraftRead.termination, rel, ↓reduceIte, false_or, Model.enabled, holds_disjList]
  constructor
  · rintro ⟨_, mem, pre⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp mem
    have hp := (h.events e).mpr he
    exact ⟨_, List.mem_map_of_mem hp, (h.pre e hp w dom).mpr pre⟩
  · rintro ⟨_, mem, pre⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp mem
    exact ⟨_, List.mem_map_of_mem ((h.events e).mp he), (h.pre e he w dom).mp pre⟩

/-! ## Defs. 4.2–4.4 over the finite domain -/

theorem DraftRead.Clauses.conj (h : a.Clauses α P) (D : EventSet) (p q : Formula) :
    a.EquivOn (P.transform D (p.conj q)) ((P.transform D p).conj (P.transform D q)) := by
  intro w dom
  rw [holds_conj, h.transform D _ w dom, h.transform D _ w dom, h.transform D _ w dom,
    DraftRead.conj a D p q w, holds_conj]

theorem DraftRead.Clauses.mono (h : a.Clauses α P) (D : EventSet) {p q : Formula}
    (ent : ∀ w, a.InDomain w → p.Holds w → q.Holds w) {w : World} (dom : a.InDomain w) :
    (P.transform D p).Holds w → (P.transform D q).Holds w := by
  rw [h.transform D _ w dom, h.transform D _ w dom]
  exact DraftRead.mono_inDomain a D ent dom

theorem DraftRead.Clauses.index_mono (h : a.Clauses α P) (C D : EventSet)
    (sub : ∀ e, C e → P.support e → D e) (p : Formula) {w : World} (dom : a.InDomain w) :
    (P.transform C p).Holds w → (P.transform D p).Holds w := by
  rw [h.transform C _ w dom, h.transform D _ w dom]
  exact DraftRead.index_mono a C D (fun e hc he => sub e hc ((h.events e).mpr he)) p w

/-- Stronger than M5a for every dependency index. -/
theorem DraftRead.Clauses.transform_true (h : a.Clauses α P) (D : EventSet)
    {w : World} (dom : a.InDomain w) : (P.transform D .tt).Holds w :=
  (h.transform D .tt w dom).mpr (DraftRead.transform_true a D w)

/-- X2 is exactly the remaining coverage obligation. -/
theorem DraftRead.Clauses.result_iff (h : a.Clauses α P) :
    a.Result α P ↔ ∀ w, a.InDomain w → a.Active w := by
  constructor
  · intro rd w dom
    apply (DraftRead.disj_iff_active a P.support w (h.exclusive w dom)).mp
    intro p q
    rw [← h.transform _ _ w dom, ← h.transform _ _ w dom, ← h.transform _ _ w dom,
      rd.disj _ p q w dom, holds_disj]
  · intro cover
    refine ⟨h, ?_⟩
    intro D p q w dom
    rw [holds_disj, h.transform D _ w dom, h.transform D _ w dom, h.transform D _ w dom]
    exact (DraftRead.disj_iff_active a D w (h.exclusive w dom)).mpr (cover w dom) p q

/-- With global R1 the existing lawful adapter represents a result on
the domain. This says nothing about P.transform on other worlds. -/
theorem DraftRead.Clauses.extension_iff (h : a.Clauses α P) (ex : Exclusive a.events a.guard) :
    (∃ T : Family, IsFamily P.support T ∧
      ∀ D p, a.EquivOn (T D p) (P.transform D p)) ↔ a.Result α P := by
  have supp : P.support = (· ∈ a.events) := funext fun e => propext (h.events e)
  rw [supp, DraftRead.Clauses.result_iff h, ← DraftRead.finite_extension_iff a ex]
  constructor
  · rintro ⟨T, law, agree⟩
    exact ⟨T, law, fun D p w dom => (agree D p w dom).trans (h.transform D p w dom)⟩
  · rintro ⟨T, law, agree⟩
    exact ⟨T, law, fun D p w dom => (agree D p w dom).trans (h.transform D p w dom).symm⟩

/-! ## Coq READ and the two conventions outside the event set -/

/-- For a Coq derivation with matching witnesses, these are precisely
the extra conditions after imposing M3a. No order or label changes. -/
theorem DraftRead.of_coq_iff (rd : Read P α a.r a.mode a.x a.value a.guard)
    (same : ∀ e, e ∈ P.events ↔ e ∈ a.events) :
    a.Result α (DraftRead.withOutside P .ff) ↔ a.mode = .relaxed ∧
      ∀ e ∈ P.events, a.EquivOn (P.pre e) (a.pre e) := by
  constructor
  · intro h
    refine ⟨(DraftRead.coq_termination_iff a rd).mp h.termination, ?_⟩
    intro e he
    simpa only [DraftRead.withOutside, he, ↓reduceIte] using h.pre e he
  · rintro ⟨rel, pre⟩
    have raw : a.Clauses α (DraftRead.withOutside P .ff) := by
      refine ⟨same, ?_, rd.label, ?_, ?_, ?_, (DraftRead.coq_termination_iff a rd).mpr rel,
        fun e _ => rd.noERegs e⟩
      · exact fun w _ e he f hf ge gf =>
          rd.exclusive e ((same e).mpr he) f ((same f).mpr hf) ⟨w, (holds_conj _ _ _).mpr ⟨ge, gf⟩⟩
      · intro e he
        change e ∈ P.events at he
        simpa only [DraftRead.withOutside, he, ↓reduceIte] using pre e he
      · exact fun _ he => ite_eq_right he
      · exact fun D p w _ => DraftRead.coq_transform a rd same D p w
    apply (DraftRead.Clauses.result_iff raw).mpr
    intro w _
    obtain ⟨e, ⟨he, hg⟩, _⟩ := read_unique rd w
    exact ⟨e, (same e).mp he, hg⟩

/-- For the canonical formulas, a Coq derivation with the same
witnesses needs global R1, coverage and R6, and empty supported order. -/
theorem DraftRead.named_coq_iff (a : DraftRead) (α : ThreadId) (edge : Event → Event → Prop)
    (irr : ∀ e, ¬ edge e e) (trans : ∀ {d e f}, edge d e → edge e f → edge d f) :
    Read (DraftRead.withOutside (a.named α edge irr trans) .tt) α a.r a.mode a.x a.value a.guard ↔
      a.mode = .relaxed ∧ Exclusive a.events a.guard ∧ (∀ w, a.Active w) ∧
      (∀ e, (a.guard e).usedERegs = []) ∧ (∀ d ∈ a.events, ∀ e ∈ a.events, ¬ edge d e) := by
  let M := a.named α edge irr trans
  constructor
  · intro rd
    refine ⟨(DraftRead.coq_termination_iff a rd).mp (fun _ _ => Iff.rfl),
      rd.exclusive, ?_, rd.noERegs, ?_⟩
    · intro w
      obtain ⟨e, he, _⟩ := read_unique rd w
      exact ⟨e, he⟩
    · intro d hd e he de
      exact rd.dep d e ((DraftRead.named_dep a α edge irr trans d e).mpr ⟨hd, he, de⟩)
  · rintro ⟨rel, ex, cover, fresh, no⟩
    refine ⟨ex, ?_, ?_, ?_, ?_, ?_, ?_, fresh⟩
    · intro e he
      change M.label e = _
      change e ∈ a.events at he
      simp only [M, DraftRead.named, ofNamed_label, he, ↓reduceIte]
    · intro e w
      change (if e ∈ a.events then a.pre e else Formula.tt).Holds w →
        (if e ∈ a.events then Formula.q a.x else .tt).Holds w
      by_cases he : e ∈ a.events <;> simp [he, DraftRead.pre]
    · intro e he
      change e ∉ a.events at he
      change (if e ∈ a.events then a.pre e else Formula.tt).Equiv .tt
      rw [ite_eq_right he]
      exact fun _ => Iff.rfl
    · exact fun D _ p s w => (DraftRead.agrees_readPT_iff a D s w).mpr (cover w) p
    · intro w
      have ne : (DraftRead.withOutside M .tt).events ≠ [] := by
        obtain ⟨e, he, _⟩ := cover w
        exact List.ne_nil_of_mem he
      change a.termination.Holds w ↔
        (if Mode.acquire.le a.mode ∧ (DraftRead.withOutside M .tt).events = [] then _ else Formula.tt).Holds w
      simp [ne, DraftRead.holds_termination, rel]
    · intro d e h
      obtain ⟨hd, he, de⟩ := (DraftRead.named_dep a α edge irr trans d e).mp h
      exact no d hd e he de

/-- Even changing the Coq value and guard witnesses cannot fix R5. -/
theorem DraftRead.Clauses.nonrelaxed (h : a.Clauses α P) (nonrel : a.mode ≠ .relaxed) :
    ¬ Denotes α (.read a.r a.x a.mode) (DraftRead.withOutside P .tt) := by
  intro den
  cases den with
  | read rd =>
    let w : World := ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => false⟩
    have dom : a.InDomain w := ⟨fun _ => a.zero, fun _ => a.zero, fun _ => a.zero⟩
    have endAt := (h.termination w dom).mp (read_terminates rd w)
    simp [DraftRead.holds_termination, nonrel, w] at endAt

end Silmaril.Proofs.Semantics.PwT
