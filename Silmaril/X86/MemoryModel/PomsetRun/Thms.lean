module

public import Silmaril.X86.MemoryModel.PomsetRun.Defs
public import Silmaril.Machine.PomsetRun.Thms
public import Silmaril.X86.MemoryModel.SparcTsoFifoFootprint.Defs
import Silmaril.Proofs.X86.MemoryModel.PomsetRun.Footprint
import Silmaril.Proofs.X86.MemoryModel.PomsetRun.Memory

/-! # SC, FIFO and footprint trace correspondence -/

public section

namespace Silmaril.X86.MemoryModel.PomsetRun

open Silmaril.Machine.PomsetRun Silmaril.Semantics Silmaril.Semantics.SparcTso
open Silmaril.Memory (Event Execution)
open SparcTsoSC (SCLinearization eventAct scRuns)
open SparcTsoFifo (encodeOn TStep observe tag ReadsShared)

universe u v w

theorem mtr_iff_execution {S : Type u} {A : Type v} {lts : Cslib.LTS S A}
    {s t : S} {as : List A} :
    lts.MTr s as t ↔ Execution lts.Tr s as t :=
  Proofs.mtr_iff_execution

variable {T X V : Type u} {P : Pomset.{v} (Event T X V)} {Q : Pomset.{v} (Act X V)}
variable {es : List (Event T X V)} {m m' : X → V} {s s' : Tso.State T X V}

theorem scLinearization_iff :
    Nonempty (SCLinearization Q es) ↔ Q.IsLinearization (es.map eventAct) :=
  Proofs.scLinearization_iff

/-- Tagging every occurrence with the same thread preserves and reflects
linearization of the action list. -/
theorem tagged_linearization_iff {t : T} {as : List (Act X V)} :
    (Q.relabel (t, ·)).IsLinearization (tag t as) ↔ Q.IsLinearization as :=
  Proofs.tagged_linearization_iff

variable [DecidableEq X]

theorem sc_iff :
    Accepts sc P m es m' ↔ P.IsLinearization es ∧ Execution Silmaril.Memory.SC.Step m es m' :=
  Proofs.sc_iff

theorem scProgram_iff :
    Accepts scProgram Q m es m' ↔
      Nonempty (SCLinearization Q es) ∧ Execution Silmaril.Memory.SC.Step m es m' :=
  Proofs.scProgram_iff

theorem scRuns_iff {c : Cmd X V} :
    es ∈ scRuns c m ↔ ∃ Q ∈ c.ppo, ∃ m', Accepts scProgram Q m es m' :=
  Proofs.scRuns_iff

/-- The consistency test uses this particular program-order extension. -/
theorem scProgram_consistent_iff (l : SCLinearization Q es) :
    (∃ m', Accepts scProgram Q m es m') ↔
      TsoConsistent Q l.order (fun x => some (m x)) :=
  Proofs.scProgram_consistent_iff l

variable [DecidableEq T]

theorem weakTso_iff :
    Accepts weakTso P s es s' ↔ P.IsLinearization es ∧ Execution Tso.WeakStep s es s' :=
  Proofs.weakTso_iff

theorem weakTso_of_sc (h : Accepts sc P m es m') :
    Accepts weakTso P (Silmaril.Memory.TSO.embed m) es (Silmaril.Memory.TSO.embed m') :=
  Proofs.weakTso_of_sc h

/-- Pointwise simulation keeps the schedule and instruction stream. The
target transitions are weak steps, including their finite internal flushes. -/
theorem weakTso_of_sc_omega {e : ℕ ≃ P.E} {actions : ℕ → Event T X V} {heaps : ℕ → X → V}
    (h : OmegaRun sc P e actions heaps) :
    OmegaRun weakTso P e actions (Silmaril.Memory.TSO.embed ∘ heaps) :=
  Proofs.weakTso_of_sc_omega h

variable {R : Pomset.{v} (T × Act X V)} {tr : List (T × Act X V)}

theorem fifo_runs_iff :
    Runs fifo R s tr s' ↔ R.IsLinearization tr ∧ Execution TStep s tr s' :=
  Proofs.fifo_runs_iff

theorem fifo_emit (tr : List (T × Act X V)) :
    tr.flatMap fifo.emit = observe tr :=
  Proofs.fifo_emit tr

/-- FIFO, shared reads and final memory must hold on the same schedule. -/
theorem fifo_iff :
    Accepts fifo R s es s' ↔ ∃ tr, R.IsLinearization tr ∧ observe tr = es ∧
      (∀ t, SparcTsoFifo.BufRun (s.buffer t) (SparcTsoFifo.proj t tr) (s'.buffer t)) ∧
      ReadsShared s tr ∧ s'.memory = SparcTsoFifo.applyWrites s.memory (tr.map Prod.snd) :=
  Proofs.fifo_iff

/-- The projection may have no instructions to absorb the final flushes. -/
theorem weak_of_fifo (h : Accepts fifo R s es s') :
    ∃ mid, Accepts weakTso (.ofList es) s es mid ∧ Silmaril.Memory.TSO.Flushes mid s' :=
  Proofs.weak_of_fifo h

/-- Completeness chooses a fresh tagged chain, without prescribing flush positions. -/
theorem fifo_of_weak (h : Accepts weakTso P s es s') (hf : ∀ t, Event.fence t ∉ es) :
    ∃ tr, Accepts fifo (.ofList tr) s es s' :=
  Proofs.fifo_of_weak h hf

theorem fifo_no_fence (h : Accepts fifo R s es s') (t : T) :
    Event.fence t ∉ es :=
  Proofs.fifo_no_fence h t

/-- Exact endpoint comparison, including the empty projection. The left
quantifies over tagged schedules and the right allows final propagation. -/
theorem fifo_exists_iff :
    (∃ R : Pomset.{0} (T × Act X V), Accepts fifo R s es s') ↔
      (∀ t, Event.fence t ∉ es) ∧
      ∃ mid, Execution Tso.WeakStep s es mid ∧ Silmaril.Memory.TSO.Flushes mid s' :=
  Proofs.fifo_exists_iff

theorem fifo_exists_nonempty_iff (ne : es ≠ []) :
    (∃ R : Pomset.{0} (T × Act X V), Accepts fifo R s es s') ↔
      (∀ t, Event.fence t ∉ es) ∧ Execution Tso.WeakStep s es s' :=
  Proofs.fifo_exists_nonempty_iff ne

/-- A selected schedule of a command without parallel composition. Thread
identity is fixed at every occurrence. -/
theorem fifo_pt_iff {c : Cmd X V} (hc : SparcTsoFifo.SingleThread c)
    {B B' : Buf X V} {Q : TPomset X V} (hQ : (Q, B') ∈ c.pt B)
    {as : List (Act X V)} (lin : Q.IsLinearization as) {t : T} (start : s.buffer t = B) :
    (∃ s', Runs fifo (Q.relabel (t, ·)) s (tag t as) s') ↔ ReadsShared s (tag t as) :=
  Proofs.fifo_pt_iff hc hQ lin start

variable {O : Type w}
variable {σ τ : BState X V} {os : List O}

/-- Forgetting the projection recovers exactly the original finite executions. -/
theorem exec_iff_footprintTrace (emit : Act X V → List O) :
    (σ, τ) ∈ Exec Q ↔ ∃ os, footprintTrace emit Q σ os τ :=
  Proofs.exec_iff_footprintTrace emit

theorem footprintTrace_linearization {emit : Act X V → List O}
    (h : footprintTrace emit Q σ os τ) :
    ∃ as, Q.IsLinearization as ∧ as.flatMap emit = os :=
  Proofs.footprintTrace_linearization h

/-- Soundness for a nonempty linear single-thread TSO denotation, from
empty buffers, on a finite domain covering every accessed location. -/
theorem exec_of_fifo_ptso {c : Cmd X V} (hc : SparcTsoFifo.SingleThread c)
    {P : TPomset X V} (hP : P ∈ c.ptso) (linear : P.IsLinear)
    {as : List (Act X V)} (ne : as ≠ [])
    {m : X → V} {s' : Tso.State PUnit.{u + 1} X V}
    (run : Runs fifo (P.relabel (PUnit.unit, ·)) ⟨m, fun _ => []⟩ (tag PUnit.unit as) s')
    (D : Finset X) (covers : ∀ e x, (P.label e).loc = some x → x ∈ D) :
    (encodeOn D m [], encodeOn D s'.memory []) ∈ Exec P :=
  Proofs.exec_of_fifo_ptso hc hP linear ne run D covers

end Silmaril.X86.MemoryModel.PomsetRun
