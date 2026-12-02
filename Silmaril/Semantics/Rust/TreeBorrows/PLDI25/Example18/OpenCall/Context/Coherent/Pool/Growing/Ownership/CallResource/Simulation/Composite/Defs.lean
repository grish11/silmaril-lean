module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Public.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint.Defs

@[expose] public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite

open Iris Iris.BI
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership

attribute [local instance] lexOrd

structure Names where
  programs : Program.Names
  borrow : Simulation.Names
  publicCalls : GName
  taint : GName

/-- The tables interpreted by the linear authority bundle. -/
structure Maps where
  calls : CallResource.Table
  tags : TagView.Table
  target : HeapView.Map
  source : HeapView.Map
  publicCalls : Public.Table
  taint : Taint.Table

def Maps.empty : Maps := ⟨∅, ∅, ∅, ∅, ∅, ∅⟩

variable {GF : BundledGFunctors} [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]
  [Program.Resource GF] [Public.Resource GF] [Taint.Resource GF]
local bi (IProp GF)

/-- The admitted interpretation uses the same physical state in every source
field and the borrow world's call name in the public-call interpretation. -/
def Interp (names : Names) (targetProgram sourceProgram : Program.Table) (scalar : OpenCall.ScalarRel)
    (maps : Maps) (target source : Sparse.State) : IProp GF :=
  iprop(Program.TablesAt names.programs targetProgram sourceProgram ∗
    World names.borrow scalar maps.calls maps.tags maps.target maps.source target source ∗
    Public.InterpAt names.publicCalls names.borrow.calls maps.publicCalls target source ∗
    Taint.InterpAt names.taint maps.taint source)

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite
