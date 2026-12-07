module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Combined.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Combined.Transfer

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Combined

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation
open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Combined

abbrev OldTable := Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.table
abbrev OldProgram := Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program.denote OldTable

/-- The combined and WriteCopy tables agree at every reached suffix lookup. -/
theorem suffix_lookup_agreement {name : String} (notMain : name ≠ "main") :
    program name = OldProgram name := lookup_agreement notMain

/-- A selected reached suffix slot has two-way step agreement. -/
theorem suffix_pool_step_iff {pool next : Example18.Pool} {i : Nat}
    (noMain : ∀ {e : Source.Expr}, pool.threads[i]? = some (.inl e) → NoMain e) :
    Concurrent.PoolStep (Activation.Step program) pool i next ↔
      Concurrent.PoolStep (Activation.Step OldProgram) pool i next :=
  pool_step_transfer_iff noMain

/-- The same exact schedule transfers when every selected reached expression is
free of the combined client's additional `main` dispatch. -/
theorem suffix_pool_steps_iff {pool last : Example18.Pool} {schedule : List Nat}
    (noMain : ∀ {p : Example18.Pool} {i : Nat} {e : Source.Expr},
      p.threads[i]? = some (.inl e) → NoMain e) :
    Concurrent.PoolSteps (Activation.Step program) pool schedule last ↔
      Concurrent.PoolSteps (Activation.Step OldProgram) pool schedule last :=
  pool_steps_transfer_iff noMain

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Combined
