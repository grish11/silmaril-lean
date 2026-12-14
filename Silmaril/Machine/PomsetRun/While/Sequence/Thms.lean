module

public import Silmaril.Machine.PomsetRun.While.Infinite.Thms
import Silmaril.Proofs.Machine.PomsetRun.While.Sequence.Split

/-! # Exact sequencing of an infinite schedule on a fixed path -/

public section

namespace Silmaril.Machine.PomsetRun.While.Sequence

open Semantics Semantics.Pomset.While

universe u v w x y

variable {S : Type u} {A : Type v} {L : Type w} {O : Type x} {M : Model S A L O}
variable {C D : Language.{y} L} {P Q : Pomset.{y} L} {a : ℕ → A} {path : ℕ → S}

/-- Infinite left with a selected (discarded) right, or a finite left
scheduled on the given prefix followed by an infinite right on the tail.
The cut counts actions, including silent ones. It may be zero. -/
theorem runsForever_seq_iff :
    RunsForever M (seq C D) a path ↔
      (RunsForever M C a path ∧ D.Nonempty) ∨
      ∃ n, (∃ P ∈ C, P.IsLinearization (List.ofFn fun i : Fin n => M.label (a i.val))) ∧
        (∀ i < n, M.lts.Tr (path i) (a i) (path (i + 1))) ∧
        RunsForever M D (fun i => a (n + i)) (fun i => path (n + i)) :=
  Proofs.runsForever_seq_iff

/-- A bounded loop unrolling can already contain an infinite execution.
The selected continuation supplies no occurrences after the infinite body. -/
theorem runsForever_unroll_succ {g : Bool → Language.{y} L} {n k : ℕ}
    (hb : P ∈ g true) (hl : P.IsLinearization (List.ofFn fun i : Fin n => M.label (a i.val)))
    (hs : ∀ i < n, M.lts.Tr (path i) (a i) (path (i + 1)))
    (hr : RunsForever M C (fun i => a (n + i)) (fun i => path (n + i)))
    (ht : (unroll g C k).Nonempty) :
    RunsForever M (unroll g C (k + 1)) a path :=
  Proofs.runsForever_unroll_succ hb hl hs hr ht

end Silmaril.Machine.PomsetRun.While.Sequence
