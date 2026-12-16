module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Examples

import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVScheduler.Workers

/-! # The recursive writers of InfiniteScheduler -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler

open _root_.SSA (Thr St)
open SSA.Pool (tid)
open Silmaril.X86.MemoryModel.Tso RaceUB InfiniteScheduler
open SchedulerRA (value agrees)
variable {X : Type} [SSA.Nom.Nominal Nat X] {root lock : Nat}
  {c d : Config X} {z : Tick} {u v : Mem}

theorem pair_matches {a b : SchedulerRA.Tree X} (ha : SSA.HasSupp a) (hb : SSA.HasSupp b) :
    Matches (((St.init a).addThr 3 b).setLock 2 .free)
      (((St.init (translate a)).addThr 3 (translate b)).setLock 2 .free) :=
  Proofs.pair_matches ha hb

theorem workers_aligned :
    Aligned 0 2 start (SchedulerRA.single 1 1) ravWorkers :=
  Proofs.workers_aligned

theorem workers_ready :
    Ready 0 2 points start :=
  Proofs.workers_ready

theorem points_closed :
    Closed 2 ravWorkers.mem.dom points :=
  Proofs.points_closed

theorem points_live (h : Bool) (t : SchedulerRA.Tree PUnit) (ok : points h t) :
    ¬ SSA.Ended t :=
  Proofs.points_live h t ok

/-- Every schedule of the two actual recursive workers, including starvation. -/
theorem workers_iff {q : Nat → RawState PUnit} {k : Nat → Tick} (first : q 0 = start)
    (b : RaceLadder.Model) :
    RawRuns b 0 q k (SchedulerRA.single 1 1) ↔
      ∃ m, m 0 = SchedulerRA.single 1 1 ∧ Lifted 0 2 ravWorkers q k m :=
  Proofs.workers_iff first b

/-- Alternation witnesses divergence even after the scheduler's fault override. -/
theorem workers_out :
    (∃ q, q 0 = start ∧ Lifted 0 2 ravWorkers q alternating (fun _ => SchedulerRA.single 1 1)) ∧
      ∃ O, SSA.RAV.outR (SSA.RAV.mach Nat) ravWorkers.control ravWorkers.mem = some O ∧ none ∈ O :=
  Proofs.workers_out

end Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler
