module

public import Silmaril.Machine.PomsetRun.Defs
public import Silmaril.Semantics.Pomset.Thms
public import Mathlib.Basic.Countable.Defs
import Silmaril.Proofs.Machine.PomsetRun.Omega
import Silmaril.Proofs.Machine.PomsetRun.Correspondence

/-! # Finite trace correspondence and infinite schedules -/

public section

namespace Silmaril.Machine.PomsetRun

open Semantics

universe u v w x y z

variable {S : Type u} {A : Type v} {L : Type w} {O : Type x}
variable {M : Model S A L O} {P : Pomset.{y} L} {s t : S} {os : List O}

theorem observed_iff :
    Trace.Runs (observedStep M) s os t ↔
      ∃ actions, M.lts.MTr s actions t ∧ actions.flatMap M.emit = os :=
  Proofs.observed_iff

theorem Accepts.observed (h : Accepts M P s os t) :
    Trace.Runs (observedStep M) s os t :=
  Proofs.Accepts.observed h

/-- Every projected execution is witnessed by a chain of its actual steps. -/
theorem observed_iff_exists :
    Trace.Runs (observedStep M) s os t ↔ ∃ Q : Pomset.{0} L, Accepts M Q s os t :=
  Proofs.observed_iff_exists

theorem observedStep_ofTrace (step : S → List O → S → Prop) :
    observedStep (ofTrace step) = step :=
  Proofs.observedStep_ofTrace step

/-- Exact finite correspondence for an arbitrary list-emitting machine. -/
theorem trace_iff_exists (step : S → List O → S → Prop) :
    Trace.Runs step s os t ↔ ∃ Q : Pomset.{0} (List O), Accepts (ofTrace step) Q s os t :=
  Proofs.trace_iff_exists step

theorem Executable.finite (h : Executable M P s) :
    Finite P.E :=
  Proofs.Executable.finite h

theorem accepts_ofList_iff {ls : List L} :
    Accepts M (.ofList ls) s os t ↔
      ∃ as, as.map M.label = ls ∧ M.lts.MTr s as t ∧ as.flatMap M.emit = os :=
  Proofs.accepts_ofList_iff

/-- Adding order constraints can only remove executions. -/
theorem Accepts.of_refinement {Q : Pomset.{z} L} (r : P.Refinement Q) (h : Accepts M Q s os t) :
    Accepts M P s os t :=
  Proofs.Accepts.of_refinement r h

theorem accepts_iso_iff {Q : Pomset.{z} L} (e : P.Iso Q) :
    Accepts M P s os t ↔ Accepts M Q s os t :=
  Proofs.accepts_iso_iff e

/-- Split on occurrences, even when some actions emit nothing. -/
theorem accepts_concat_iff {Q : Pomset.{y} L} :
    Accepts M (P.concat Q) s os t ↔
      ∃ m xs ys, Accepts M P s xs m ∧ Accepts M Q m ys t ∧ xs ++ ys = os :=
  Proofs.accepts_concat_iff

/-- Pure order criterion. No transition availability or fairness follows. -/
theorem omega_schedule_iff :
    (∃ e : ℕ ≃ P.E, ∀ i j, P.lt (e i) (e j) → i < j) ↔
      Infinite P.E ∧ Countable P.E ∧ P.PastFinite :=
  Proofs.omega_schedule_iff

variable {e : ℕ ≃ P.E} {action : ℕ → A} {state : ℕ → S}

/-- Keep the state path and all output chunks, including empty ones.
The converse uses a stream-shaped pomset; it does not recover a given order. -/
theorem observed_path_iff_exists {out : ℕ → List O} :
    (∀ i, observedStep M (state i) (out i) (state (i + 1))) ↔
      ∃ (Q : Pomset.{0} L) (f : ℕ ≃ Q.E) (as : ℕ → A),
        OmegaRun M Q f as state ∧ ∀ i, M.emit (as i) = out i :=
  Proofs.observed_path_iff_exists

/-- A projected execution determines a path and batches, but need not
determine the original order. The witness may use a fresh chain. -/
theorem exists_omegaRun (run : InfTrace.InfRuns (observedStep M) s) :
    ∃ (Q : Pomset.{0} L) (f : ℕ ≃ Q.E) (as : ℕ → A),
      OmegaRun M Q f as run.states ∧ ∀ i, M.emit (as i) = run.events i :=
  observed_path_iff_exists.mp run.coherent

/-- Weaken the order without changing any transition or its output. -/
theorem OmegaRun.of_refinement {Q : Pomset.{z} L} (r : Q.Refinement P)
    (h : OmegaRun M P e action state) :
    OmegaRun M Q (e.trans r.toEquiv.symm) action state :=
  Proofs.OmegaRun.of_refinement r h

theorem OmegaRun.diverges (h : OmegaRun M P e action state) :
    Trace.Diverges (observedStep M) (state 0) :=
  Proofs.OmegaRun.diverges h

/-- Execute precisely the first n occurrences, with the same endpoints and
output as the given infinite run. -/
theorem OmegaRun.initial (h : OmegaRun M P e action state) (n : ℕ) :
    ∃ D : P.FinitePrefix, D.events = {a | e.symm a < n} ∧
      Runs M D.toPomset (state 0) (List.ofFn (fun i : Fin n => action i.val)) (state n) :=
  Proofs.OmegaRun.initial h n

theorem OmegaRun.prefixAccepts (h : OmegaRun M P e action state) (n : ℕ) :
    PrefixAccepts M P (state 0)
      ((List.ofFn (fun i : Fin n => action i.val)).flatMap M.emit) (state n) :=
  Proofs.OmegaRun.prefixAccepts h n

/-- Both prefix representations concatenate the same batches in step order. -/
theorem OmegaRun.toInfRuns_prefixEvents (h : OmegaRun M P e action state) (n : ℕ) :
    h.toInfRuns.prefixEvents n =
      (List.ofFn (fun i : Fin n => action i.val)).flatMap M.emit :=
  Proofs.OmegaRun.toInfRuns_prefixEvents h n

end Silmaril.Machine.PomsetRun
