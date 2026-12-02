module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Match
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Singleton

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent

open OpenCall (Program ResultRel)

variable {target source : Program} {world : World} {observe : ResultRel}
variable {sim : Simulation target source world observe}

/-- A successor-closed witness provides every finite budget at the same initial rank. -/
theorem bounded {rank : Nat} {t s : Config} (held : sim.related rank t s) (budget : Nat) :
    MatchAt target source world observe budget rank t.1 t.2 s.1 s.2 :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.bounded held budget

/-- Use the bounded relation when its uniform successor obligation has been established. -/
def of_uniform (uniform : UniformAdvance target source world observe) :
    Simulation target source world observe :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.of_uniform uniform

/-- The uniform bridge starts from the bounded relation at its fixed rank. -/
theorem of_uniform_related (uniform : UniformAdvance target source world observe)
    {rank : Nat} {t s : Config} :
    (of_uniform uniform).related rank t s ↔ AllBudgets target source world observe rank t s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.of_uniform_related uniform

/-- Match the actual finite target chunk and preserve the same relation at its endpoint. -/
theorem advance_trace {rank n : Nat} {t s t' : Config}
    (held : sim.related rank t s) (run : Trace target n t t') :
    ∃ count rank' s', Trace source count s s' ∧ sim.related rank' t' s' ∧
      (count = 0 → rank' ≤ rank ∧ (0 < n → rank' < rank)) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.advance_trace held run

/-- Choose a coherent chain of source witnesses along the supplied target stream. -/
theorem match_stream {initialT initialS : Config} {rank : Nat}
    (run : Stream target initialT) (held : sim.related rank initialT initialS) :
    Nonempty (Match sim run initialS rank) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.match_stream run held

/-- Positive singleton chunks are fair rounds of the physical scheduler. -/
theorem stream_schedules {initial : Config} {program : Program} (run : Stream program initial) :
    ∃ scheduled : Concurrent.ScheduledRun (Entry.Scheduled.Step program) initial.pool,
      scheduled.Fair ∧ ∀ n, scheduled.pool n = (run.point n).pool ∧
        scheduled.schedule n = List.replicate (run.count n) 0 :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.stream_schedules run

/-- Project actual singleton rounds with exact pools and selection lists. -/
theorem project_schedule {initial : Config} {program : Program}
    (run : Concurrent.ScheduledRun (Entry.Scheduled.Step program) initial.pool) :
    ∃ stream : Stream program initial, ∀ n,
      (stream.point n).pool = run.pool n ∧ run.schedule n = List.replicate (stream.count n) 0 :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.project_schedule run

/-- Replay the positive chunks of one chain as a fair physical source execution. -/
theorem reblock {initialT initialS : Config} {rank : Nat}
    {run : Stream target initialT} (matched : Match sim run initialS rank) :
    Nonempty (Reblocked matched) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.reblock matched

/-- Match an actual singleton schedule with one chain and its fair reblocking. -/
theorem match_singleton_schedule {initialT initialS : Config} {rank : Nat}
    (actual : Concurrent.ScheduledRun (Entry.Scheduled.Step target) initialT.pool)
    (held : sim.related rank initialT initialS) :
    ∃ stream : Stream target initialT,
      (∀ n, (stream.point n).pool = actual.pool n ∧ actual.schedule n = List.replicate (stream.count n) 0) ∧
      ∃ matched : Match sim stream initialS rank, Nonempty (Reblocked matched) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.match_singleton_schedule actual held

/-- Transfer fair divergence for the physical singleton pools. -/
theorem fair_divergence {initialT initialS : Config} {rank : Nat}
    (held : sim.related rank initialT initialS)
    (diverges : Concurrent.FairDiverges (Entry.Scheduled.Step target) initialT.pool) :
    Concurrent.FairDiverges (Entry.Scheduled.Step source) initialS.pool :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.fair_divergence held diverges

/-- A coherent witness gives safety, finite observations, and fair divergence transfer in the singleton runtime. -/
theorem singleton_adequacy {initialT initialS : Config} {rank : Nat}
    (held : sim.related rank initialT initialS) :
    (Concurrent.FairDiverges (Entry.Scheduled.Step target) initialT.pool →
      Concurrent.FairDiverges (Entry.Scheduled.Step source) initialS.pool) ∧
    (∀ {schedule : List Nat} {last : Pool} {v : Source.Result},
      Concurrent.PoolSteps (Entry.Scheduled.Step target) initialT.pool schedule last →
      last.threads[0]? = some (.inr v) →
      ∃ sourceSchedule sourceLast w,
        Concurrent.PoolSteps (Entry.Scheduled.Step source) initialS.pool sourceSchedule sourceLast ∧
        sourceLast.threads[0]? = some (.inr w) ∧ world last.state sourceLast.state ∧ observe v w) ∧
    Concurrent.PoolSafe (Entry.Scheduled.Step target) initialT.pool :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.singleton_adequacy held

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent
