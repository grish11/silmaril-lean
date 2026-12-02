module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Delayed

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

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing
