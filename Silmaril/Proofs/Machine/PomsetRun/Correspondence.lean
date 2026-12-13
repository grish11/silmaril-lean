module

public import Silmaril.Machine.PomsetRun.Defs
public import Silmaril.Semantics.Pomset.Thms

public section

namespace Silmaril.Machine.PomsetRun

open Semantics

universe u v w x y z

variable {S : Type u} {A : Type v} {L : Type w} {O : Type x}
variable {M : Model S A L O} {P : Pomset.{y} L} {s t : S} {os : List O}

namespace Proofs

theorem observed_iff :
    Trace.Runs (observedStep M) s os t ↔
      ∃ actions, M.lts.MTr s actions t ∧ actions.flatMap M.emit = os := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], .refl, rfl⟩
    | cons h _ ih =>
      obtain ⟨a, ha, rfl⟩ := h
      obtain ⟨as, has, rfl⟩ := ih
      exact ⟨a :: as, .stepL ha has, List.flatMap_cons⟩
  · rintro ⟨as, run, rfl⟩
    induction run with
    | refl => exact .refl _
    | stepL h _ ih => rw [List.flatMap_cons]; exact .cons ⟨_, h, rfl⟩ ih

theorem Accepts.observed (h : Accepts M P s os t) :
    Trace.Runs (observedStep M) s os t := by
  obtain ⟨as, ⟨_, run⟩, out⟩ := h
  exact observed_iff.mpr ⟨as, run, out⟩

/-- Every projected execution is witnessed by a chain of its actual steps. -/
theorem observed_iff_exists :
    Trace.Runs (observedStep M) s os t ↔ ∃ Q : Pomset.{0} L, Accepts M Q s os t := by
  constructor
  · intro h
    obtain ⟨as, run, out⟩ := observed_iff.mp h
    exact ⟨.ofList _, as, ⟨Pomset.isLinearization_ofList _, run⟩, out⟩
  · rintro ⟨Q, h⟩
    exact Accepts.observed h

theorem observedStep_ofTrace (step : S → List O → S → Prop) :
    observedStep (ofTrace step) = step := by
  funext s os t
  simp [observedStep, ofTrace]

/-- Exact finite correspondence for an arbitrary list-emitting machine. -/
theorem trace_iff_exists (step : S → List O → S → Prop) :
    Trace.Runs step s os t ↔ ∃ Q : Pomset.{0} (List O), Accepts (ofTrace step) Q s os t := by
  rw [← observed_iff_exists, observedStep_ofTrace]

theorem Executable.finite (h : Executable M P s) :
    Finite P.E := by
  obtain ⟨_, _, _, ⟨lin, _⟩, _⟩ := h
  exact lin.finite

theorem accepts_ofList_iff {ls : List L} :
    Accepts M (.ofList ls) s os t ↔
      ∃ as, as.map M.label = ls ∧ M.lts.MTr s as t ∧ as.flatMap M.emit = os := by
  constructor
  · rintro ⟨as, ⟨lin, run⟩, out⟩
    exact ⟨as, lin.eq_of_ofList, run, out⟩
  · rintro ⟨as, rfl, run, out⟩
    exact ⟨as, ⟨Pomset.isLinearization_ofList _, run⟩, out⟩

/-- Adding order constraints can only remove executions. -/
theorem Accepts.of_refinement {Q : Pomset.{z} L} (r : P.Refinement Q) (h : Accepts M Q s os t) :
    Accepts M P s os t := by
  obtain ⟨as, ⟨⟨e, hl, ho⟩, run⟩, out⟩ := h
  refine ⟨as, ⟨⟨e.trans r.toEquiv.symm, ?_, ?_⟩, run⟩, out⟩
  · intro i
    rw [← r.label_eq, Equiv.trans_apply, Equiv.apply_symm_apply, hl]
  · intro i j hij
    apply ho
    simpa only [Equiv.trans_apply, Equiv.apply_symm_apply] using r.lt_imp hij

theorem accepts_iso_iff {Q : Pomset.{z} L} (e : P.Iso Q) :
    Accepts M P s os t ↔ Accepts M Q s os t := by
  exact ⟨Accepts.of_refinement e.symm.toRefinement, Accepts.of_refinement e.toRefinement⟩

/-- Split on occurrences, even when some actions emit nothing. -/
theorem accepts_concat_iff {Q : Pomset.{y} L} :
    Accepts M (P.concat Q) s os t ↔
      ∃ m xs ys, Accepts M P s xs m ∧ Accepts M Q m ys t ∧ xs ++ ys = os := by
  constructor
  · rintro ⟨as, ⟨lin, run⟩, rfl⟩
    obtain ⟨ls, rs, h, hl, hr⟩ := lin.split_concat
    let left := as.take ls.length
    let right := as.drop ls.length
    have split : left ++ right = as := List.take_append_drop _ _
    have l : left.map M.label = ls := by simp [left, List.map_take, h]
    have r : right.map M.label = rs := by simp [right, List.map_drop, h]
    rw [← split] at run ⊢
    obtain ⟨m, h₁, h₂⟩ := Cslib.LTS.MTr.split run
    exact ⟨m, _, _, ⟨left, ⟨l.symm ▸ hl, h₁⟩, rfl⟩,
      ⟨right, ⟨r.symm ▸ hr, h₂⟩, rfl⟩, List.flatMap_append.symm⟩
  · rintro ⟨m, _, _, ⟨as, ⟨ha, ra⟩, rfl⟩, ⟨bs, ⟨hb, rb⟩, rfl⟩, rfl⟩
    refine ⟨as ++ bs, ⟨?_, Cslib.LTS.MTr.comp _ ra rb⟩, List.flatMap_append⟩
    rw [List.map_append]
    exact ha.concat_append hb

end Proofs

end Silmaril.Machine.PomsetRun
