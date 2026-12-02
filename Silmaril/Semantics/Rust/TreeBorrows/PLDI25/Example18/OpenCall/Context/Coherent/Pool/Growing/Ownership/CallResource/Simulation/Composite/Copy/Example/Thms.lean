module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Example.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Example

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Example

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Example
open Iris Iris.BI Iris.Std.PartialMap

attribute [local instance] lexOrd

variable {GF : BundledGFunctors} [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]
  [CallResource.Simulation.Program.Resource GF] [CallResource.Public.Resource GF] [Taint.Resource GF]
local bi (IProp GF)

/-- Actual two-byte copies across different Reserved entries. The source
returns poison at the first byte and the second allocation is framed. -/
theorem copy_two_bytes :
    ⊢ |==> ∃ names : Composite.Names,
      WithPublicHeap (GF := GF) names ∅ ∅ PublicScalar.Observation maps (state false) (state true) ∗
      Results names.borrow.tags names.publicCalls (value false) (value true) ∗
      PublicScalar.At names.borrow.tags names.publicCalls (state false) (state true) (2, 0) ∗
      ⌜(state true).blocks 1 ≠ (state false).blocks 1 ∧
        Source.PrimStep Source.CopyBindHead (.copy (.place place)) (state false) (.val (value false))
          (state false) [] ∧
        Source.PrimStep Source.CopyBindHead (.copy (.place place)) (state true) (.val (value true))
          (state true) []⌝ :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Example.copy_two_bytes

/-- A root read physically freezes the target child's two Active entries.
The source child stays Frozen, and the other allocation keeps its observation. -/
theorem copy_freezes_child :
    ⊢ |==> ∃ names : Composite.Names,
      WithPublicHeap (GF := GF) names ∅ ∅ PublicScalar.Observation freezeMaps
        (freezeState false .frozen) (freezeState true .frozen) ∗
      Results names.borrow.tags names.publicCalls (value false) (value true) ∗
      PublicScalar.At names.borrow.tags names.publicCalls (freezeState false .frozen)
        (freezeState true .frozen) (2, 0) ∗
      ⌜(freezeState false .frozen).blocks 1 ≠ (freezeState false .active).blocks 1 ∧
        Source.PrimStep Source.CopyBindHead (.copy (.place freezePlace))
          (freezeState false .active) (.val (value false)) (freezeState false .frozen) [] ∧
        Source.PrimStep Source.CopyBindHead (.copy (.place freezePlace))
          (freezeState true .frozen) (.val (value true)) (freezeState true .frozen) []⌝ :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Example.copy_freezes_child

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Example
