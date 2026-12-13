module

public import Silmaril.X86.MemoryModel.PomsetRun.Defs
public import Silmaril.Machine.PomsetRun.Thms
import Silmaril.X86.MemoryModel.SparcTsoSC.Thms
import Silmaril.X86.MemoryModel.SparcTsoFifo.Thms
import Silmaril.X86.MemoryModel.Tso.Thms

public section

namespace Silmaril.X86.MemoryModel.PomsetRun

open Silmaril.Machine.PomsetRun Silmaril.Semantics Silmaril.Semantics.SparcTso
open Silmaril.Memory (Event Execution)
open SparcTsoSC (SCLinearization eventAct scRuns)
open SparcTsoFifo (TStep observe tag ReadsShared)

universe u v w

namespace Proofs

theorem mtr_iff_execution {S : Type u} {A : Type v} {lts : Cslib.LTS S A}
    {s t : S} {as : List A} :
    lts.MTr s as t ↔ Execution lts.Tr s as t := by
  constructor
  · intro h
    induction h with
    | refl => exact .nil _
    | stepL h _ ih => exact .cons h ih
  · intro h
    induction h with
    | nil => exact .refl
    | cons h _ ih => exact .stepL h ih

variable {T X V : Type u} {P : Pomset.{v} (Event T X V)} {Q : Pomset.{v} (Act X V)}
variable {es : List (Event T X V)} {m m' : X → V} {s s' : Tso.State T X V}

theorem scLinearization_iff :
    Nonempty (SCLinearization Q es) ↔ Q.IsLinearization (es.map eventAct) := by
  constructor
  · rintro ⟨l⟩
    exact l.isLinearization
  · rintro ⟨f, hl, ho⟩
    refine ⟨⟨(finCongr (List.length_map _).symm).trans f, fun i => ?_, fun i j hij => ?_⟩⟩
    · rw [Equiv.trans_apply, hl]; simp
    · exact ho _ _ hij

/-- Tagging every occurrence with the same thread preserves and reflects
linearization of the action list. -/
theorem tagged_linearization_iff {t : T} {as : List (Act X V)} :
    (Q.relabel (t, ·)).IsLinearization (tag t as) ↔ Q.IsLinearization as := by
  unfold tag
  constructor
  · rintro ⟨f, hl, ho⟩
    refine ⟨(finCongr (List.length_map _).symm).trans f, fun i => ?_, fun i j h => ho _ _ h⟩
    have eq := congrArg Prod.snd (hl (Fin.cast (List.length_map _).symm i))
    change Q.label (f (Fin.cast (List.length_map _).symm i)) = as.get i
    simpa [Pomset.relabel] using eq
  · rintro ⟨f, hl, ho⟩
    refine ⟨(finCongr (List.length_map _)).trans f, fun i => ?_, fun i j h => ho _ _ h⟩
    simp [Pomset.relabel]
    exact hl _

variable [DecidableEq X]

theorem sc_iff :
    Accepts sc P m es m' ↔ P.IsLinearization es ∧ Execution Silmaril.Memory.SC.Step m es m' := by
  simp [Accepts, Runs, sc, mtr_iff_execution]

theorem scProgram_iff :
    Accepts scProgram Q m es m' ↔
      Nonempty (SCLinearization Q es) ∧ Execution Silmaril.Memory.SC.Step m es m' := by
  simp [scLinearization_iff, Accepts, Runs, scProgram, sc, mtr_iff_execution]

theorem scRuns_iff {c : Cmd X V} :
    es ∈ scRuns c m ↔ ∃ Q ∈ c.ppo, ∃ m', Accepts scProgram Q m es m' := by
  simp only [scRuns, SparcTsoSC.scTraces, Set.mem_ofPred_eq, scProgram_iff]
  constructor
  · rintro ⟨⟨Q, hQ, l⟩, m', h⟩
    exact ⟨Q, hQ, m', l, h⟩
  · rintro ⟨Q, hQ, m', l, h⟩
    exact ⟨⟨Q, hQ, l⟩, m', h⟩

/-- The consistency test uses this particular program-order extension. -/
theorem scProgram_consistent_iff (l : SCLinearization Q es) :
    (∃ m', Accepts scProgram Q m es m') ↔
      TsoConsistent Q l.order (fun x => some (m x)) := by
  rw [SparcTsoSC.tsoConsistent_iff_execution]
  simp [scProgram_iff, show Nonempty (SCLinearization Q es) from ⟨l⟩]

variable [DecidableEq T]

theorem weakTso_iff :
    Accepts weakTso P s es s' ↔ P.IsLinearization es ∧ Execution Tso.WeakStep s es s' := by
  simp [Accepts, Runs, weakTso, mtr_iff_execution]

theorem weakTso_of_sc (h : Accepts sc P m es m') :
    Accepts weakTso P (Silmaril.Memory.TSO.embed m) es (Silmaril.Memory.TSO.embed m') := by
  obtain ⟨lin, run⟩ := sc_iff.mp h
  exact weakTso_iff.mpr ⟨lin, Tso.of_sc_execution run⟩

/-- Pointwise simulation keeps the schedule and instruction stream. The
target transitions are weak steps, including their finite internal flushes. -/
theorem weakTso_of_sc_omega {e : ℕ ≃ P.E} {actions : ℕ → Event T X V} {heaps : ℕ → X → V}
    (h : OmegaRun sc P e actions heaps) :
    OmegaRun weakTso P e actions (Silmaril.Memory.TSO.embed ∘ heaps) := by
  exact ⟨h.ordered, h.labels, fun i => Silmaril.Memory.TSO.of_sc_step (h.steps i)⟩

variable {R : Pomset.{v} (T × Act X V)} {tr : List (T × Act X V)}

theorem fifo_runs_iff :
    Runs fifo R s tr s' ↔ R.IsLinearization tr ∧ Execution TStep s tr s' := by
  simp [Runs, fifo, mtr_iff_execution]

theorem fifo_emit (tr : List (T × Act X V)) :
    tr.flatMap fifo.emit = observe tr := by
  induction tr with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons, ih]
    cases p with | mk t a => cases a <;> simp [fifo, observe, SparcTsoFifo.toEvent]

/-- FIFO, shared reads and final memory must hold on the same schedule. -/
theorem fifo_iff :
    Accepts fifo R s es s' ↔ ∃ tr, R.IsLinearization tr ∧ observe tr = es ∧
      (∀ t, SparcTsoFifo.BufRun (s.buffer t) (SparcTsoFifo.proj t tr) (s'.buffer t)) ∧
      ReadsShared s tr ∧ s'.memory = SparcTsoFifo.applyWrites s.memory (tr.map Prod.snd) := by
  simp only [Accepts, fifo_runs_iff, fifo_emit, SparcTsoFifo.exec_iff, and_assoc]
  exact exists_congr fun _ => by tauto

/-- The projection may have no instructions to absorb the final flushes. -/
theorem weak_of_fifo (h : Accepts fifo R s es s') :
    ∃ mid, Accepts weakTso (.ofList es) s es mid ∧ Silmaril.Memory.TSO.Flushes mid s' := by
  obtain ⟨tr, run, out⟩ := h
  rw [fifo_emit] at out
  obtain ⟨mid, weak, flush⟩ := SparcTsoFifo.weak_of_tagged (fifo_runs_iff.mp run).2
  exact ⟨mid, weakTso_iff.mpr ⟨Pomset.isLinearization_ofList _, out ▸ weak⟩, flush⟩

/-- Completeness chooses a fresh tagged chain, without prescribing flush positions. -/
theorem fifo_of_weak (h : Accepts weakTso P s es s') (hf : ∀ t, Event.fence t ∉ es) :
    ∃ tr, Accepts fifo (.ofList tr) s es s' := by
  obtain ⟨tr, run, out⟩ := SparcTsoFifo.tagged_of_weak (weakTso_iff.mp h).2 hf
  exact ⟨tr, tr, fifo_runs_iff.mpr ⟨Pomset.isLinearization_ofList _, run⟩,
    (fifo_emit tr).trans out⟩

theorem fifo_no_fence (h : Accepts fifo R s es s') (t : T) :
    Event.fence t ∉ es := by
  obtain ⟨tr, _, out⟩ := h
  rw [← out, fifo_emit, observe, List.mem_filterMap]
  rintro ⟨⟨t', a⟩, _, eq⟩
  cases a <;> simp [SparcTsoFifo.toEvent] at eq

private theorem lift_flushes (h : Silmaril.Memory.TSO.Flushes s s') :
    ∃ tr, Execution TStep s tr s' ∧ observe tr = [] := by
  induction h with
  | refl => exact ⟨[], .nil _, rfl⟩
  | tail _ step ih =>
    obtain ⟨tr, run, silent⟩ := ih
    obtain ⟨t, x, v, flush⟩ := SparcTsoFifo.flush_iff.mp step
    refine ⟨tr ++ [(t, .write x v)], run.append (.cons flush (.nil _)), ?_⟩
    simpa [observe, SparcTsoFifo.toEvent] using silent

/-- Exact endpoint comparison, including the empty projection. The left
quantifies over tagged schedules and the right allows final propagation. -/
theorem fifo_exists_iff :
    (∃ R : Pomset.{0} (T × Act X V), Accepts fifo R s es s') ↔
      (∀ t, Event.fence t ∉ es) ∧
      ∃ mid, Execution Tso.WeakStep s es mid ∧ Silmaril.Memory.TSO.Flushes mid s' := by
  constructor
  · rintro ⟨R, h⟩
    obtain ⟨mid, run, flush⟩ := weak_of_fifo h
    exact ⟨fifo_no_fence h, mid, (weakTso_iff.mp run).2, flush⟩
  · rintro ⟨hf, mid, run, flush⟩
    obtain ⟨tr, path, out⟩ := SparcTsoFifo.tagged_of_weak run hf
    obtain ⟨tail, last, silent⟩ := lift_flushes flush
    exact ⟨.ofList (tr ++ tail), tr ++ tail,
      fifo_runs_iff.mpr ⟨Pomset.isLinearization_ofList _, path.append last⟩,
      by simp [List.flatMap_append, fifo_emit, out, silent]⟩

private theorem absorb_flushes (run : Execution Tso.WeakStep s es s') (ne : es ≠ [])
    {last : Tso.State T X V} (flush : Silmaril.Memory.TSO.Flushes s' last) :
    Execution Tso.WeakStep s es last := by
  induction run with
  | nil => exact (ne rfl).elim
  | @cons s m f a as step rest ih =>
    cases as with
    | nil =>
      cases rest
      obtain ⟨b, c, pre, visible, post⟩ := step
      exact .cons ⟨b, c, pre, visible, post.trans flush⟩ (.nil _)
    | cons => exact .cons step (ih (by simp) flush)

theorem fifo_exists_nonempty_iff (ne : es ≠ []) :
    (∃ R : Pomset.{0} (T × Act X V), Accepts fifo R s es s') ↔
      (∀ t, Event.fence t ∉ es) ∧ Execution Tso.WeakStep s es s' := by
  rw [fifo_exists_iff]
  constructor
  · rintro ⟨hf, mid, run, flush⟩
    exact ⟨hf, absorb_flushes run ne flush⟩
  · rintro ⟨hf, run⟩
    exact ⟨hf, s', run, .refl⟩

/-- A selected schedule of a command without parallel composition. Thread
identity is fixed at every occurrence. -/
theorem fifo_pt_iff {c : Cmd X V} (hc : SparcTsoFifo.SingleThread c)
    {B B' : Buf X V} {Q : TPomset X V} (hQ : (Q, B') ∈ c.pt B)
    {as : List (Act X V)} (lin : Q.IsLinearization as) {t : T} (start : s.buffer t = B) :
    (∃ s', Runs fifo (Q.relabel (t, ·)) s (tag t as) s') ↔ ReadsShared s (tag t as) := by
  simp only [fifo_runs_iff, tagged_linearization_iff, lin, true_and]
  exact SparcTsoFifo.exists_exec_of_pt_iff hc hQ lin start

end Proofs

end Silmaril.X86.MemoryModel.PomsetRun
