module

public import Silmaril.Machine.PomsetRun.Defs
public import Silmaril.X86.MemoryModel.SparcTsoSC.ProgramOrder.Defs
public import Silmaril.X86.MemoryModel.SparcTsoFifo.Defs
public import Silmaril.Semantics.SparcTso.Execution.Defs

/-! # Word-granular SC and TSO pomset executions -/

@[expose] public section

namespace Silmaril.X86.MemoryModel.PomsetRun

open Silmaril.Machine.PomsetRun Silmaril.Semantics Silmaril.Semantics.SparcTso
open Silmaril.Memory (Event)

universe u v w

variable {T X V : Type u} [DecidableEq X]

/-- SC instruction occurrences, retaining thread and fence labels. -/
def sc : Model (X → V) (Event T X V) (Event T X V) (Event T X V) :=
  ⟨⟨Silmaril.Memory.SC.Step⟩, id, fun a => [a]⟩

/-- Match the labels of a paper program order. The trace still records the
thread of each instruction, and each matched skip is an observable SC fence. -/
def scProgram : Model (X → V) (Event T X V) (Act X V) (Event T X V) :=
  ⟨sc.lts, SparcTsoSC.eventAct, fun a => [a]⟩

/-- Each occurrence is a visible instruction, including fences. Finite
pre- and post-flushes belong to the transition witness, outside the pomset. -/
def weakTso [DecidableEq T] :
    Model (Tso.State T X V) (Event T X V) (Event T X V) (Event T X V) :=
  ⟨⟨Tso.WeakStep⟩, id, fun a => [a]⟩

/-- Thread-tagged paper actions. A write consumes a FIFO flush occurrence,
a buffered write emits a store, a read emits a load and skip stutters.
There is no fence action. -/
def fifo [DecidableEq T] :
    Model (Tso.State T X V) (T × Act X V) (T × Act X V) (Event T X V) :=
  ⟨⟨SparcTsoFifo.TStep⟩, id, fun a => (SparcTsoFifo.toEvent a.1 a.2).toList⟩

/-- Retain the witness of the paper's footprint semantics before projecting
its labels. Identical labels do not identify occurrences. -/
def footprintTrace {O : Type w} (emit : Act X V → List O) (P : Pomset.{v} (Act X V))
    (σ : BState X V) (os : List O) (τ : BState X V) : Prop :=
  σ.Finite ∧ ∃ es : List P.E, Lin P (es.map .inl) ∧
    (es.map P.label).flatMap emit = os ∧
    ∃ f ∈ zeroFp P (es.map .inl), BState.Sub f.1 σ ∧ τ = BState.upd σ f.2

end Silmaril.X86.MemoryModel.PomsetRun
