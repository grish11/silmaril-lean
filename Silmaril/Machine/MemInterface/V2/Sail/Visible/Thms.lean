module

public import Silmaril.Machine.MemInterface.V2.Sail.Visible.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.Visible.Correspondence

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Visible

open Control
open V2.X86 Silmaril.X86.MemoryModel.Tso
open Cslib (LTS)
open Relation (ReflTransGen)

variable {T Q S : Type} {P : Program x86Interface T Q}

/-- At instruction granularity SC is exactly the intersection of the
control language with the byte machine's executions. -/
theorem sc_iff (P : Program x86Interface T Q) (q q' : Q) (s u : Mem) (es : List (XEvent T)) :
    Runs (P.run sc noEnv) (q, s) es (q', u) ↔
      Runs P.schedule q es q' ∧ Execution SCStep s es u :=
  Proofs.sc_iff P q q' s u es

/-- TSO can propagate independently, even when the instruction word is empty. -/
theorem tso_iff [DecidableEq T] (P : Program x86Interface T Q) (q q' : Q)
    (s u : XState T) (es : List (XEvent T)) :
    Runs (P.run tso XFlush) (q, s) es (q', u) ↔
      Runs P.schedule q es q' ∧ ∃ a, Execution XWeakStep s es a ∧ XFlushes a u :=
  Proofs.tso_iff P q q' s u es

/-- SC embeds into TSO with empty buffers at both endpoints. -/
theorem of_sc [DecidableEq T] {q q' : Q} {s u : Mem} {es : List (XEvent T)}
    (h : Runs (P.run sc noEnv) (q, s) es (q', u)) :
    Runs (P.run tso XFlush) (q, xembed s) es (q', xembed u) :=
  Proofs.of_sc h

/-- The usual machine execution needs no trailing propagation witness for
nonempty instruction traces, or when all initial buffers are empty. -/
theorem tso_execution_iff [DecidableEq T] (P : Program x86Interface T Q) (q q' : Q)
    (s u : XState T) (es : List (XEvent T)) (h : es ≠ [] ∨ ∀ t, s.buffer t = []) :
    Runs (P.run tso XFlush) (q, s) es (q', u) ↔
      Runs P.schedule q es q' ∧ Execution XWeakStep s es u :=
  Proofs.tso_execution_iff P q q' s u es h

/-- Use `Factors.infinite` for the SC instruction stream. -/
theorem sc_instructions (P : Program x86Interface T Q) :
    Factors (instructions (P.run sc noEnv)) (instructions P.schedule) ⟨SCStep⟩ :=
  Proofs.sc_instructions P

/-- Use `Factors.infinite` for the TSO instruction stream. Each block has
an instruction, so no initial buffer restriction is needed. -/
theorem tso_instructions [DecidableEq T] (P : Program x86Interface T Q) :
    Factors (instructions (P.run tso XFlush)) (instructions P.schedule) ⟨XWeakStep⟩ :=
  Proofs.tso_instructions P

/-- Splitting and concatenating blocks gives both directions on one infinite
execution. A run with a silent infinite suffix has no such partition. -/
theorem productive_iff {E : Type} (L : LTS Q (Tick T E))
    (qs : Cslib.ωSequence Q) (es : Cslib.ωSequence E) :
    Productive L qs es ↔ (instructions L).OmegaExecution qs es :=
  Proofs.productive_iff L qs es

/-- Productive SC executions coincide at all sampled control and memory states. -/
theorem sc_productive (P : Program x86Interface T Q)
    (xs : Cslib.ωSequence (Q × Mem)) (es : Cslib.ωSequence (XEvent T)) :
    Productive (P.run sc noEnv) xs es ↔ Productive P.schedule (xs.map Prod.fst) es ∧
      ∀ i, SCStep (xs i).2 (es i) (xs (i + 1)).2 := by
  rw [productive_iff, productive_iff]
  exact (sc_instructions P).infinite xs es

/-- Productive TSO executions retain all FIFOs at instruction boundaries. -/
theorem tso_productive [DecidableEq T] (P : Program x86Interface T Q)
    (xs : Cslib.ωSequence (Q × XState T)) (es : Cslib.ωSequence (XEvent T)) :
    Productive (P.run tso XFlush) xs es ↔ Productive P.schedule (xs.map Prod.fst) es ∧
      ∀ i, XWeakStep (xs i).2 (es i) (xs (i + 1)).2 := by
  rw [productive_iff, productive_iff]
  exact (tso_instructions P).infinite xs es

end Silmaril.Machine.MemInterface.V2.Sail.Visible
