module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Delayed
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Nested

namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing

open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Client (program)
open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Delayed
  (initial born childCode childResult asynchronous_birth)
open Entry.Interleaved.FinitePools
open Entry.Interleaved.FinitePools.Fork

example :
    Fork.Step (program true) (initial true) 1 [childCode true] (born true) ∧
    Fork.Step (program false) (initial false) 1 [childCode false] (born false) ∧
    (born true).threads[2]? = some (.inr childResult) ∧ activeAt (born false) 2 ∧
    (∃ matched : Fair.Run (program false) (born false), matched.Fair ∧
      2 ∈ matched.schedule 0 ∧ (matched.pool 1).threads[2]? = some (.inr childResult)) ∧
    (∃ matched : Fair.Run (program false) (initial false), matched.Fair) :=
  asynchronous_birth

section

open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Nested
  (child grandchild nested parked checked_execution observes_grandchild)
open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Nested
  renaming born → firstChild, initial → nestedInitial

example :
    Fork.Step (program true) (nestedInitial true) 1 [child true] (firstChild true) ∧
    Fork.Step (program false) (nestedInitial false) 1 [child false] (firstChild false) ∧
    Fork.Step (program true) (firstChild true) 2 [grandchild true] (nested true) ∧
    Fork.Step (program false) (firstChild false) 2 [grandchild false] (nested false) ∧
    Finite.Steps (program true) (nested true) [0, 0, 1, 1, 2, 1, 0, 0] parked ∧
    (parked.threads[4]? = some (.inr (.val [.integer 59]))) ∧
    (∃ matched : Fair.Run (program false) (nestedInitial false), matched.Fair) :=
  checked_execution

example :
    ∃ js last, Finite.Steps (program false) (nestedInitial false) js last ∧
      last.threads[3]? = some (.inr (.val [.integer 53])) :=
  observes_grandchild

end

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing
