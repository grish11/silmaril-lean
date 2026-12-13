module

public import Silmaril.X86.MemoryModel.PomsetRun.Defs
public import Silmaril.X86.MemoryModel.SparcTsoFifoFootprint.Defs
import Silmaril.Semantics.Pomset.Thms
import Silmaril.Semantics.SparcTso.Execution.Thms
import Silmaril.X86.MemoryModel.SparcTsoFifoFootprint.Thms
import Silmaril.Proofs.X86.MemoryModel.PomsetRun.Memory

public section

namespace Silmaril.X86.MemoryModel.PomsetRun

open Silmaril.Machine.PomsetRun Silmaril.Semantics Silmaril.Semantics.SparcTso
open SparcTsoFifo (tag encodeOn)

universe u v w

namespace Proofs

private theorem local_slots {A : Type u} {B : Type v} (xs : List (A ⊕ B))
    (localOnly : ∀ b, Sum.inr b ∉ xs) : ∃ es : List A, xs = es.map .inl := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨es, rfl⟩ := ih (fun b h => localOnly b (List.mem_cons_of_mem _ h))
    cases x with
    | inr b => exact (localOnly b (by simp)).elim
    | inl a => exact ⟨a :: es, rfl⟩

variable {X V : Type u} [DecidableEq X] {O : Type w} {Q : Pomset.{v} (Act X V)}
variable {σ τ : BState X V} {os : List O}

/-- Forgetting the projection recovers exactly the original finite executions. -/
theorem exec_iff_footprintTrace (emit : Act X V → List O) :
    (σ, τ) ∈ Exec Q ↔ ∃ os, footprintTrace emit Q σ os τ := by
  constructor
  · rintro ⟨fin, slots, lin, foot⟩
    obtain ⟨es, rfl⟩ := local_slots slots lin.2
    exact ⟨_, fin, es, lin, rfl, foot⟩
  · rintro ⟨os, fin, es, lin, _, foot⟩
    exact ⟨fin, _, lin, foot⟩

theorem footprintTrace_linearization {emit : Act X V → List O}
    (h : footprintTrace emit Q σ os τ) :
    ∃ as, Q.IsLinearization as ∧ as.flatMap emit = os := by
  obtain ⟨_, es, lin, out, _⟩ := h
  obtain ⟨nd, all, order⟩ := (Lin.iff_pairwise es).mp lin
  exact ⟨_, Pomset.IsLinearization.of_list es nd all order, out⟩

/-- Soundness for a nonempty linear single-thread TSO denotation, from
empty buffers, on a finite domain covering every accessed location. -/
theorem exec_of_fifo_ptso {c : Cmd X V} (hc : SparcTsoFifo.SingleThread c)
    {P : TPomset X V} (hP : P ∈ c.ptso) (linear : P.IsLinear)
    {as : List (Act X V)} (ne : as ≠ [])
    {m : X → V} {s' : Tso.State PUnit.{u + 1} X V}
    (run : Runs fifo (P.relabel (PUnit.unit, ·)) ⟨m, fun _ => []⟩ (tag PUnit.unit as) s')
    (D : Finset X) (covers : ∀ e x, (P.label e).loc = some x → x ∈ D) :
    (encodeOn D m [], encodeOn D s'.memory []) ∈ Exec P := by
  obtain ⟨tagged, path⟩ := fifo_runs_iff.mp run
  have lin := tagged_linearization_iff.mp tagged
  obtain ⟨_, _, reads, mem⟩ := SparcTsoFifo.exec_tag_iff.mp path
  rw [mem]
  exact SparcTsoFifo.mem_exec_of_ptso hc hP linear lin ne m reads D covers

end Proofs

end Silmaril.X86.MemoryModel.PomsetRun
