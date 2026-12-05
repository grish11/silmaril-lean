module

public import Silmaril.Logic.Smt.DPLLT.Mixed.Defs
public import Silmaril.Logic.Smt.DPLLT.Thms
public import Silmaril.Logic.Smt.DPLLT.Clausification.Thms
public import Silmaril.Logic.Reduction.Thms
public import Silmaril.Logic.SAT.LRAT.Thms

/-! # Mixed obligations: soundness

`clausalReduction` and `sourceReduction` are `SoundReduction`s. Valid lemmas and an
unsatisfiable strengthened CNF refute the source problem, by `DPLLT.unsat_of_learned_unsat`
and `Clausification.unsat_of_learned_unsat` respectively. `checker` pairs any sound
lemma checker with the existing LRAT checker.

Lemmas are appended only as obligations, so an unchecked clause cannot strengthen the
skeleton. The converse is not stated: rejected evidence proves nothing.
-/

@[expose] public section

namespace Silmaril.Logic.Smt.DPLLT.Mixed

open Clausification (AtomTest)

variable {U : Type} {A : Uflia.Signature U} {test : Option (AtomTest A)}

theorem lemmas_of_emit {atoms : AtomMap A} {cnf : SAT.CNF} {lemmas : Problem atoms}
    (h : ∀ q ∈ emit cnf lemmas, Obligation.Valid q) : ∀ C ∈ lemmas, ValidClause atoms C :=
  fun C hC => h (.inl ⟨_, C⟩) (List.mem_cons_of_mem _ (List.mem_map_of_mem hC))

theorem cnf_of_emit {atoms : AtomMap A} {cnf : SAT.CNF} {lemmas : Problem atoms}
    (h : ∀ q ∈ emit cnf lemmas, Obligation.Valid q) : cnf.Unsat :=
  h (.inr cnf) List.mem_cons_self

/-- Theory lemmas and the strengthened clausal CNF reduce unsatisfiability of the recomposed
problem. -/
def clausalReduction : SoundReduction (Clausal.Unsat (A := A)) (Obligation.Valid (A := A)) :=
  .ofList Clausal.obligations fun _ h => unsat_of_learned_unsat (lemmas_of_emit h) (cnf_of_emit h)

/-- Theory lemmas and the strengthened skeleton CNF reduce source unsatisfiability. -/
def sourceReduction (test : Option (AtomTest A) := none) :
    SoundReduction (Source.Unsat (A := A) (test := test)) (Obligation.Valid (A := A)) :=
  .ofList Source.obligations fun _ h =>
    Clausification.unsat_of_learned_unsat (lemmas_of_emit h) (cnf_of_emit h)

/-- The existing LRAT checker, for the propositional obligation. -/
def lrat : SoundChecker SAT.CNF.Unsat (fun _ => List SAT.LRAT.Step) :=
  ⟨SAT.LRAT.check, SAT.LRAT.check_sound⟩

/-- A theory checker for the lemmas and LRAT for the strengthened CNF. -/
def checker {Evidence : Lemma A → Type} (theory : SoundChecker Lemma.Valid Evidence) :
    SoundChecker Obligation.Valid (Sum.elim Evidence fun _ => List SAT.LRAT.Step) :=
  theory.sum lrat

/-- One LRAT refutation of the strengthened CNF and one accepted certificate per lemma
discharge every emitted obligation. -/
theorem checked_emit {Evidence : Lemma A → Type} (theory : SoundChecker Lemma.Valid Evidence)
    {atoms : AtomMap A} {cnf : SAT.CNF} {lemmas : Problem atoms}
    (accepted : ∀ C ∈ lemmas, ∃ e, theory.check ⟨atoms, C⟩ e = true)
    (proof : List SAT.LRAT.Step) (refutes : SAT.LRAT.check cnf proof = true) :
    ∀ q ∈ emit cnf lemmas, ∃ e, (checker theory).check q e = true := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨proof, refutes⟩
  · obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hq
    exact accepted C hC

theorem Clausal.unsat_of_lrat {Evidence : Lemma A → Type}
    (theory : SoundChecker Lemma.Valid Evidence) (p : Clausal A)
    (accepted : ∀ C ∈ p.lemmas, ∃ e, theory.check ⟨_, C⟩ e = true)
    (proof : List SAT.LRAT.Step) (refutes : SAT.LRAT.check p.cnf proof = true) : p.Unsat :=
  clausalReduction.certifyChecked (checker theory) (checked_emit theory accepted proof refutes)

theorem Source.unsat_of_lrat {Evidence : Lemma A → Type}
    (theory : SoundChecker Lemma.Valid Evidence) (p : Source A test)
    (accepted : ∀ C ∈ p.lemmas, ∃ e, theory.check ⟨_, C⟩ e = true)
    (proof : List SAT.LRAT.Step) (refutes : SAT.LRAT.check p.cnf proof = true) :
    p.problem.Unsat :=
  (sourceReduction test).certifyChecked (checker theory) (checked_emit theory accepted proof refutes)

end Silmaril.Logic.Smt.DPLLT.Mixed
