module

public import Silmaril.Semantics.PwT.DraftRead.Defs
public import Silmaril.Semantics.PwT.Denotation.Thms

public section

namespace Silmaril.Proofs.Semantics.PwT
open Silmaril.Semantics Silmaril.Semantics.PwT

/-! ## The finite universal quantifier and guarded cases -/

theorem DraftRead.holds_fallback (a : DraftRead) (p : Formula) (w : World) :
    (a.fallback p).Holds w ↔ ∀ z ∈ a.values, p.Holds (w.setReg a.r z) := by
  simp [DraftRead.fallback]
  simp [Formula.Holds, Expr.eval]

/-- Elimination of the draft binder ∀s. ψ[s/r] with a fresh ordinary
register s. All other free variables keep their original valuations. -/
theorem DraftRead.fallback_fresh (a : DraftRead) (p : Formula) (w : World)
    (s : Reg) (fresh : s ∉ p.usedRegs) :
    (a.fallback p).Holds w ↔ ∀ z ∈ a.values, (p.substReg a.r (.reg s)).Holds (w.setReg s z) := by
  rw [DraftRead.holds_fallback]
  have same (z : Value) : p.Holds (w.setReg a.r z) ↔ (p.substReg a.r (.reg s)).Holds (w.setReg s z) := by
    have no : s ∉ (p.substReg a.r (.val z)).usedRegs := by
      simp [Formula.used_regs_subst_reg, Expr.usedRegs, fresh]
    have eq := Formula.nin_subst_reg _ s (.val z) no
    have val := congrArg (fun q : Formula => q.eval w) eq
    simp only [eval_substReg, Expr.eval] at val
    have assigned : (w.setReg s z).reg s = z := by simp [World.setReg]
    simp only [Formula.Holds, eval_substReg, Expr.eval, assigned, val]
  simp only [same]

theorem DraftRead.holds_termination (a : DraftRead) (w : World) :
    a.termination.Holds w ↔ a.mode = .relaxed ∨ (a.Active w ∧ w.q a.x) := by
  by_cases rel : a.mode = .relaxed
  · simp [DraftRead.termination, rel]
  simp only [DraftRead.termination, rel, ↓reduceIte, false_or, holds_disjList]
  constructor
  · rintro ⟨_, mem, pre⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp mem
    simp only [DraftRead.pre, he, ↓reduceIte, holds_conj] at pre
    exact ⟨⟨e, he, pre.1⟩, pre.2⟩
  · rintro ⟨⟨e, he, active⟩, q⟩
    refine ⟨_, List.mem_map_of_mem he, ?_⟩
    simpa [DraftRead.pre, he, active] using (show (Formula.q a.x).Holds w from q)

theorem DraftRead.transform_eq_formula (a : DraftRead) (D : EventSet) [DecidablePred D] (p : Formula) :
    a.transform D p = a.formula D p := by
  have eq : (inferInstance : DecidablePred D) = fun e => Classical.propDecidable (D e) :=
    Subsingleton.elim _ _
  unfold DraftRead.transform
  rw [← eq]

private theorem parts (a : DraftRead) (D : EventSet) [DecidablePred D] (p : Formula) (w : World) :
    (a.transform D p).Holds w ↔
      (∀ e ∈ a.events, (a.guard e).Holds w →
        (readCase a.r a.x e (a.value e) (decide (D e)) p).Holds w) ∧
      (¬ a.Active w → ∀ z ∈ a.values, p.Holds (w.setReg a.r z)) := by
  rw [DraftRead.transform_eq_formula]
  simp [DraftRead.formula, DraftRead.Active, DraftRead.holds_fallback]

/-- Exact R4 with κ(e) in the inner implication. No exclusivity,
coverage or event-register freshness assumption is needed. -/
theorem DraftRead.holds_transform (a : DraftRead) (D : EventSet) (p : Formula) (w : World) :
    (a.transform D p).Holds w ↔ ∀ z, a.Requires D w z → p.Holds (w.setReg a.r z) := by
  classical
  rw [parts]
  have step (e : Event) (he : e ∈ a.events) (active : (a.guard e).Holds w) :
      (readCase a.r a.x e (a.value e) (decide (D e)) p).Holds w ↔
        (((a.pre e).Holds w → a.value e = w.ereg e ∨ (¬ D e ∧ w.loc a.x = w.ereg e)) →
          p.Holds (w.setReg a.r (w.ereg e))) := by
    rw [holds_readCase]
    simp only [decide_eq_false_iff_not, DraftRead.pre, he, ↓reduceIte, holds_conj, active, true_and]
    rfl
  constructor
  · rintro ⟨cases, absent⟩ z (⟨e, he, active, rfl, premise⟩ | ⟨none, hz⟩)
    · exact (step e he active).mp (cases e he active) premise
    · exact absent none z hz
  · intro h
    exact ⟨fun e he active => (step e he active).mpr (fun premise => h _ (.inl ⟨e, he, active, rfl, premise⟩)),
      fun none z hz => h z (.inr ⟨none, hz⟩)⟩

/-- On a finite-domain world, every postcondition evaluation stays in the domain. -/
theorem DraftRead.requires_inDomain (a : DraftRead) {D : EventSet} {w : World} {z : Value}
    (dom : a.InDomain w) (req : a.Requires D w z) : a.InDomain (w.setReg a.r z) := by
  have hz : z ∈ a.values := by
    rcases req with ⟨e, _, _, rfl, _⟩ | ⟨_, mem⟩
    · exact dom.2.2 e
    · exact mem
  refine ⟨dom.1, ?_, dom.2.2⟩
  intro s
  by_cases h : a.r = s <;> simp [World.setReg, h, hz, dom.2.1]

theorem DraftRead.inactive (a : DraftRead) (D : EventSet) (p : Formula) (w : World)
    (none : ¬ a.Active w) : (a.transform D p).Holds w ↔ (a.fallback p).Holds w := by
  classical
  rw [parts, DraftRead.holds_fallback]
  exact ⟨fun h => h.2 none, fun h => ⟨fun e he hg => (none ⟨e, he, hg⟩).elim, fun _ => h⟩⟩

/-! ## Laws and the exact disjunction obstruction -/

theorem DraftRead.conj (a : DraftRead) (D : EventSet) (p q : Formula) :
    (a.transform D (p.conj q)).Equiv ((a.transform D p).conj (a.transform D q)) := by
  intro w; simp only [DraftRead.holds_transform, holds_conj]
  exact ⟨fun h => ⟨fun z hz => (h z hz).1, fun z hz => (h z hz).2⟩,
    fun h z hz => ⟨h.1 z hz, h.2 z hz⟩⟩

theorem DraftRead.mono (a : DraftRead) (D : EventSet) {p q : Formula} (h : p.Entails q) :
    (a.transform D p).Entails (a.transform D q) := by
  intro w
  rw [DraftRead.holds_transform, DraftRead.holds_transform]
  exact fun all z hz => h _ (all z hz)

theorem DraftRead.index_mono (a : DraftRead) (C D : EventSet) (sub : ∀ e, C e → e ∈ a.events → D e)
    (p : Formula) : (a.transform C p).Entails (a.transform D p) := by
  intro w
  rw [DraftRead.holds_transform, DraftRead.holds_transform]
  intro h z req
  apply h z
  rcases req with ⟨e, he, hg, val, premise⟩ | fallback
  · left
    refine ⟨e, he, hg, val, fun pre => ?_⟩
    exact (premise pre).imp_right (fun ⟨no, eq⟩ => ⟨fun hc => no (sub e hc he), eq⟩)
  · exact .inr fallback

/-- M5a holds even where R4 fails disjunction. -/
theorem DraftRead.transform_true (a : DraftRead) (D : EventSet) : (a.transform D .tt).Tautology := by
  intro w; simp [DraftRead.holds_transform]

/-- Two required values can be separated by equality to one of them
and its negation. Empty sets of required values preserve disjunction. -/
theorem DraftRead.disj_at_iff (a : DraftRead) (D : EventSet) (w : World) :
    (∀ p q, (a.transform D (p.disj q)).Holds w ↔
      (a.transform D p).Holds w ∨ (a.transform D q).Holds w) ↔
    ∀ u v, a.Requires D w u → a.Requires D w v → u = v := by
  constructor
  · intro law u v hu hv
    let p := Formula.eqEE (.reg a.r) (.val u)
    have all : (a.transform D (p.disj p.neg)).Holds w :=
      (DraftRead.holds_transform _ _ _ _).mpr (by intro z _; simp; grind)
    rcases (law p p.neg).mp all with yes | no
    · have eq := (DraftRead.holds_transform _ _ _ _).mp yes v hv
      symm; simpa [p, Formula.Holds, Formula.eval, Expr.eval, World.setReg] using eq
    · have ne := (DraftRead.holds_transform _ _ _ _).mp no u hu
      simp [p, Formula.Holds, Formula.eval, Expr.eval, World.setReg] at ne
  · intro unique p q
    simp only [DraftRead.holds_transform, holds_disj]
    constructor
    · intro all
      by_cases haveValue : ∃ z, a.Requires D w z
      · obtain ⟨z, hz⟩ := haveValue
        rcases all z hz with l | r
        · exact .inl (fun v hv => unique z v hz hv ▸ l)
        · exact .inr (fun v hv => unique z v hz hv ▸ r)
      · exact .inl (fun z hz => (haveValue ⟨z, hz⟩).elim)
    · exact fun h z hz => h.imp (fun l => l z hz) (fun r => r z hz)

/-- Pointwise R1 suffices. At an uncovered world R4 requires both 0 and
1, for every D. This statement also applies just to in-domain worlds. -/
theorem DraftRead.disj_iff_active (a : DraftRead) (D : EventSet) (w : World)
    (unique : ∀ e ∈ a.events, ∀ f ∈ a.events, (a.guard e).Holds w → (a.guard f).Holds w → e = f) :
    (∀ p q, (a.transform D (p.disj q)).Holds w ↔
      (a.transform D p).Holds w ∨ (a.transform D q).Holds w) ↔ a.Active w := by
  rw [DraftRead.disj_at_iff]
  constructor
  · intro same
    by_contra none
    have impossible := same 0 1 (.inr ⟨none, a.zero⟩) (.inr ⟨none, a.one⟩)
    cases impossible
  · intro active u v hu hv
    obtain ⟨e, he, ge, rfl, _⟩ := hu.resolve_right (fun h => h.1 active)
    obtain ⟨f, hf, gf, rfl, _⟩ := hv.resolve_right (fun h => h.1 active)
    rw [unique e he f hf ge gf]

/-- Existing IsPT quantifies over all natural-valued worlds. Coverage
restricted to the finite domain alone does not give this instance. -/
theorem DraftRead.isPT_iff (a : DraftRead) (ex : Exclusive a.events a.guard) (D : EventSet) :
    IsPT (a.transform D) ↔ ∀ w, a.Active w := by
  have point (w : World) := DraftRead.disj_iff_active a D w
    (fun e he f hf l r => ex e he f hf ⟨w, (holds_conj _ _ _).mpr ⟨l, r⟩⟩)
  constructor
  · intro pt w
    exact (point w).mp (fun p q => (pt.disj p q w).trans (holds_disj _ _ _))
  · intro cover
    exact ⟨fun p q w => ((point w).mpr (cover w) p q).trans (holds_disj _ _ _).symm,
      DraftRead.conj a D, DraftRead.mono a D⟩

theorem DraftRead.isFamily_iff (a : DraftRead) (ex : Exclusive a.events a.guard) :
    IsFamily (· ∈ a.events) a.transform ↔ ∀ w, a.Active w := by
  constructor
  · exact fun h => (DraftRead.isPT_iff a ex _).mp (h.pt (fun _ => False))
  · exact fun cover => ⟨fun D => (DraftRead.isPT_iff a ex D).mpr cover, DraftRead.index_mono a⟩

/-- X3 also holds for entailment restricted to the finite domain. -/
theorem DraftRead.mono_inDomain (a : DraftRead) (D : EventSet) {p q : Formula}
    (h : ∀ w, a.InDomain w → p.Holds w → q.Holds w) {w : World} (dom : a.InDomain w) :
    (a.transform D p).Holds w → (a.transform D q).Holds w := by
  rw [DraftRead.holds_transform, DraftRead.holds_transform]
  exact fun all z hz => h _ (DraftRead.requires_inDomain a dom hz) (all z hz)

/-! ## Comparison with the fixed-location Coq rules -/

/-- For any single fallback register, agreement on every postcondition
is exactly activity at this world. R1 is unnecessary. -/
theorem DraftRead.agrees_readPT_iff (a : DraftRead) (D : EventSet) [DecidablePred D]
    (s : Reg) (w : World) :
    (∀ p, (a.transform D p).Holds w ↔ (readPT a.events a.r a.x a.value a.guard D s p).Holds w) ↔
      a.Active w := by
  constructor
  · intro agree
    by_contra none
    let p := Formula.eqEE (.reg a.r) (.val (w.reg s))
    have hit : (readPT a.events a.r a.x a.value a.guard D s p).Holds w := by
      rw [holds_readPT]
      refine ⟨fun e he hg => (none ⟨e, he, hg⟩).elim, ?_⟩
      intro _
      simp [p, Formula.Holds, Formula.eval, Expr.eval, World.setReg]
    have every := (agree p).mpr hit
    rw [DraftRead.inactive a _ _ _ none, DraftRead.holds_fallback] at every
    have zero := every 0 a.zero
    have one := every 1 a.one
    simp [p, Formula.Holds, Formula.eval, Expr.eval, World.setReg] at zero one
    grind
  · intro active p
    rw [parts, holds_readPT]
    obtain ⟨e, he, hg⟩ := active
    have h : a.Active w := ⟨e, he, hg⟩
    exact ⟨fun l => ⟨l.1, fun no => (no e he hg).elim⟩, fun r => ⟨r.1, fun no => (no h).elim⟩⟩

/-- A Coq READ forces coverage. Its R4 agrees even if event lists
differ in enumeration or multiplicity. No comparison of R3 is implied. -/
theorem DraftRead.coq_transform (a : DraftRead) {P : Model} {α : ThreadId}
    (rd : Read P α a.r a.mode a.x a.value a.guard) (same : ∀ e, e ∈ P.events ↔ e ∈ a.events)
    (D : EventSet) (p : Formula) : (P.transform D p).Equiv (a.transform D p) := by
  classical
  intro w
  obtain ⟨e, ⟨he, hg⟩, _⟩ := read_unique rd w
  rw [rd.transform D p a.r w, read_τ_def_more same _ _ _ _ _ _ _ w]
  exact ((DraftRead.agrees_readPT_iff a D a.r w).mpr ⟨e, (same e).mp he, hg⟩ p).symm

/-- An acquiring or SC Coq READ always terminates. Even in the finite
domain, the all-zero valuation with Q false separates R5. -/
theorem DraftRead.coq_termination_iff (a : DraftRead) {P : Model} {α : ThreadId}
    (rd : Read P α a.r a.mode a.x a.value a.guard) :
    (∀ w, a.InDomain w → (P.termination.Holds w ↔ a.termination.Holds w)) ↔ a.mode = .relaxed := by
  constructor
  · intro agree
    let w : World := ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => false⟩
    have dom : a.InDomain w := ⟨fun _ => a.zero, fun _ => a.zero, fun _ => a.zero⟩
    have endAt := (agree w dom).mp (read_terminates rd w)
    simpa [DraftRead.holds_termination, w] using endAt
  · exact fun rel w _ => iff_of_true (read_terminates rd w)
      ((DraftRead.holds_termination a w).mpr (.inl rel))

/-- Under global R1, a lawful family agreeing on all finite-domain
worlds exists exactly when those worlds are covered. A fixed-register
fallback gives one extension outside the domain. It need not be a Coq READ. -/
theorem DraftRead.finite_extension_iff (a : DraftRead) (ex : Exclusive a.events a.guard) :
    (∃ T : Family, IsFamily (· ∈ a.events) T ∧
      ∀ D p w, a.InDomain w → ((T D p).Holds w ↔ (a.transform D p).Holds w)) ↔
    ∀ w, a.InDomain w → a.Active w := by
  constructor
  · rintro ⟨T, law, agree⟩ w dom
    let D : EventSet := fun _ => False
    apply (DraftRead.disj_iff_active a D w
      (fun e he f hf l r => ex e he f hf ⟨w, (holds_conj _ _ _).mpr ⟨l, r⟩⟩)).mp
    intro p q
    rw [← agree D _ w dom, ← agree D _ w dom, ← agree D _ w dom, (law.pt D).disj p q w, holds_disj]
  · intro cover
    classical
    let T : Family := fun D => readPT a.events a.r a.x a.value a.guard D a.r
    refine ⟨T, family_read a.events a.r a.x a.value a.guard a.r ex ?_, ?_⟩
    · intro D inst p w
      have eq : inst = fun e => Classical.propDecidable (D e) := Subsingleton.elim _ _
      subst inst; rfl
    · exact fun D p w dom => ((DraftRead.agrees_readPT_iff a D a.r w).mpr (cover w dom) p).symm

end Silmaril.Proofs.Semantics.PwT
