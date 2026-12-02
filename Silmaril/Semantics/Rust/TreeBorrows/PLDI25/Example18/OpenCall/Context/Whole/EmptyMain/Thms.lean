module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.Boot
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.Pool

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain

/-- The main body constructs the public, rooted referent and starts with an empty logical ownership map. -/
theorem prepared_initial :
    Initial noWrites Eq Eq view owners referent.location referent.tag bindings prepared prepared :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.prepared_initial

/-- The original installed tables meet the actual f and g lookup contracts. -/
theorem tables : CallTables (program true) (program false) noWrites Eq Eq :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.tables

/-- The physical singleton pool dispatches main, allocates and initializes the
referent, and binds the incoming pointer through the reference rule. -/
theorem bootstrap_pool (target : Bool) :
    Concurrent.PoolSteps (Entry.Scheduled.Step (program target)) start (List.replicate 8 0)
      (PhaseScheduler.runtimePool (asThread (caller target), prepared)) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.bootstrap_pool target

/-- The installed main body needs no free operands from its caller. -/
theorem main_closed (target : Bool) : freeNames (main target).body = [] :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.main_closed target

/-- Match the resolved main bodies from the physical empty state, including startup and cleanup. -/
theorem main_match :
    AtAll (program true) (program false) MainWorld Eq startExpr Sparse.empty startExpr Sparse.empty :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.main_match

/-- Every reachable running target slot has a physical next step. -/
theorem target_safe : Concurrent.PoolSafe (Entry.Scheduled.Step (program true)) start :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.target_safe

/-- Match every finite observation at main with the same result in a physical source run. -/
theorem match_return {schedule : List Nat} {last : Pool} {value : Source.Result}
    (run : Concurrent.PoolSteps (Entry.Scheduled.Step (program true)) start schedule last)
    (result : last.threads[0]? = some (.inr value)) :
    ∃ schedule' last',
      Concurrent.PoolSteps (Entry.Scheduled.Step (program false)) start schedule' last' ∧
      last'.threads[0]? = some (.inr value) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.match_return run result

/-- The certified finite behavior is witnessed by a physical execution of target main. -/
theorem target_returns :
    ∃ schedule last,
      Concurrent.PoolSteps (Entry.Scheduled.Step (program true)) start schedule last ∧
      last.threads[0]? = some (.inr (.val [])) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.target_returns

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain
