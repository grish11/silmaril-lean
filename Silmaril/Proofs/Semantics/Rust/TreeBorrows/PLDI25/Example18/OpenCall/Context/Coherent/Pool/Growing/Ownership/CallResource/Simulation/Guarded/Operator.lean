module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Body.Defs

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded
open Iris Iris.OFE Iris.BI

variable {GF : BundledGFunctors} {Phase : Type}

local bi (IProp GF)

theorem body_contractive (targetStep sourceStep : Step) (world localResources post : Assertion GF Phase) :
    Contractive (body targetStep sourceStep world localResources post) := ⟨by
    intro n x y aligned p
    unfold body Outcome Advance
    refine BI.wand_ne.ne .rfl (BIUpdate.bupd_ne.ne ?_)
    refine BI.or_ne.ne .rfl (BI.sep_ne.ne .rfl ?_)
    refine BI.forall_ne fun next => BI.wand_ne.ne .rfl (BIUpdate.bupd_ne.ne ?_)
    refine BI.exists_ne fun phase => BI.exists_ne fun back => BI.sep_ne.ne .rfl ?_
    refine Contractive.distLater_dist fun m earlier => BI.sep_ne.ne .rfl ?_
    exact aligned m earlier (p.after phase next back)⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded
