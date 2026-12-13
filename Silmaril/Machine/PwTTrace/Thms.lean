module

public import Silmaril.Machine.PwTTrace.Defs
public import Silmaril.Semantics.PwT.Sequence.Thms
import Silmaril.Machine.PomsetRun.Thms
import Silmaril.Proofs.Machine.PwTTrace.Correspondence

public section

namespace Silmaril.Machine.PwTTrace

open Semantics.PwT

/-- Transport schedules through the model's name bijection in both directions. -/
theorem schedule_iff (P : Model) (word : List Action) :
    Schedule P word ↔ P.core.IsLinearization word :=
  Proofs.Machine.PwTTrace.schedule_iff P word

/-- Numbering by position gives a chain exactly when it preserves and
reflects the whole order. The support list may contain duplicates. -/
theorem schedule_chain_iff (P : Model) (xs word : List Action)
    (support : ∀ e, e ∈ P.events ↔ e < xs.length)
    (labels : ∀ i : Fin xs.length, P.label i.val = xs.get i)
    (order : ∀ i j : Fin xs.length, P.dep i.val j.val ↔ i < j) :
    Schedule P word ↔ word = xs :=
  Proofs.Machine.PwTTrace.schedule_chain_iff P xs word support labels order

theorem joint_iff (P : Model) :
    Joint P ↔ P.Consistent (P.termination.conj (.conjList (P.events.map P.pre))) :=
  Proofs.Machine.PwTTrace.joint_iff P

theorem joint_of_complete {P : Model} (h : P.Complete) : Joint P :=
  Proofs.Machine.PwTTrace.joint_of_complete h

variable {O S A : Type*} {P : Model} {M : Cslib.LTS S A} {label : A → Action}
  {emit : Action → List O} {s t : S} {out : List O}

/-- Exact image of finite linearizations, subject to the logical side conditions. -/
theorem observes_iff :
    Observes P emit out ↔ P.WF ∧ Joint P ∧
      ∃ word, P.core.IsLinearization word ∧ word.flatMap emit = out := by
  simp only [Observes, schedule_iff]

theorem observes_complete_iff (h : P.Complete) :
    Observes P emit out ↔ ∃ word, P.core.IsLinearization word ∧ word.flatMap emit = out := by
  simp only [observes_iff, h.wf, joint_of_complete h, true_and]

theorem observes_equiv {Q : Model} (h : P.Equivalent Q) :
    Observes P emit out ↔ Observes Q emit out :=
  ⟨Proofs.Machine.PwTTrace.observes_of_equivalent h,
    Proofs.Machine.PwTTrace.observes_of_equivalent (equivalent_symm h)⟩

/-- The machine must execute the same word that supplies the linearization. -/
theorem realizes_iff :
    Realizes P M label emit s out t ↔ P.WF ∧ Joint P ∧
      ∃ actions, P.core.IsLinearization (actions.map label) ∧
        M.MTr s actions t ∧ actions.flatMap (emit ∘ label) = out := by
  simp only [Realizes, schedule_iff]

/-- Acceptance on the same occurrence order retains one common machine word.
Well-formedness and joint possibility remain conditions on the PwT model. -/
theorem realizes_iff_accepts :
    Realizes P M label emit s out t ↔
      P.WF ∧ Joint P ∧ PomsetRun.Accepts (machineModel M label emit) P.core s out t := by
  simp only [realizes_iff, PomsetRun.Accepts, PomsetRun.Runs, machineModel, and_assoc]

theorem realizes_sound (h : Realizes P M label emit s out t) :
    Observes P emit out ∧ Trace.Runs (projectedStep M label emit) s out t := by
  refine ⟨?_, (realizes_iff_accepts.mp h).2.2.observed⟩
  obtain ⟨wf, joint, actions, sched, _, rfl⟩ := h
  exact ⟨wf, joint, actions.map label, sched, List.flatMap_map ..⟩

/-! ## Laws inherited at the same result -/

variable {α : ThreadId} {a b c : Stmt}

theorem stmt_seq_assoc :
    StmtObserves α (.seq a (.seq b c)) emit out ↔
      StmtObserves α (.seq (.seq a b) c) emit out := by
  simp only [StmtObserves, seq_assoc α a b c]

theorem stmt_skip_left :
    StmtObserves α (.seq .skip a) emit out ↔ StmtObserves α a emit out := by
  simp only [StmtObserves, skip_seq_id_left]

theorem stmt_skip_right :
    StmtObserves α (.seq a .skip) emit out ↔ StmtObserves α a emit out := by
  simp only [StmtObserves, skip_seq_id_right]

theorem stmt_if_closure {e : Expr} (h : StmtObserves α (.seq (.ite e a b) c) emit out) :
    StmtObserves α (.ite e (.seq a c) (.seq b c)) emit out := by
  obtain ⟨P, d, o⟩ := h
  exact ⟨P, if_closure d, o⟩

end Silmaril.Machine.PwTTrace
