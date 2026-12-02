module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Lifting

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External

open OpenCall (Program callExpr)
open Iris Iris.BI

variable {GF : BundledGFunctors} {Phase : Type}
variable {target source : Program} {world localResources post : Assertion GF Phase}
variable {ext : ResultRel GF} {site : Site} {slot : Nat}

local bi (IProp GF)

/-- Bind arbitrary related results by a paired physical let step before guarded resumption. -/
theorem resume_let (frame : CodeFrame world localResources) :
    let sim := Sim (Activation.Step target) (Activation.Step source) world localResources post;
    ⊢ (∀ p : Position Phase, ∀ rt : Source.Result, ∀ rs : Source.Result,
      ⌜p.slot = slot ∧ site.atRhs slot p.target p.source rt.toExpr rs.toExpr⌝ -∗
      ext slot rt rs -∗ ▷ sim (site.bound p rt rs)) -∗ Resume ext site slot sim :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.resume_let frame

/-- Open a call without assuming it is installed, restoring resources after actual source replay. -/
theorem expose_call {p : Position Phase} {phase : Phase} {ready : Example18.Pool}
    {vt vs : Source.Result} {sim : Assertion GF Phase}
    (atCall : site.atRhs p.slot p.target ready (callExpr site.name vt) (callExpr site.name vs))
    (replay : Replay (Activation.Step source) p.slot p.source ready)
    (restore : (world p ∗ localResources p) ⊢ |==>
      (world (p.after phase p.target ready) ∗ localResources (p.after phase p.target ready))) :
    ⊢ Input (Activation.Step source) world localResources p ∗
      ext p.slot vt vs ∗ Resume ext site p.slot sim ==∗
      Request (Activation.Step source) world localResources ext site sim p :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.expose_call atCall replay restore

/-- Resolve source lookup from physical safety, dispatch both installed immediate-result bodies,
and apply the open continuation at their actual pools. -/
theorem close_returning {p : Position Phase}
    (table : Returning target source ext site p.slot)
    (frame : CodeFrame world localResources) :
    let sim := Sim (Activation.Step target) (Activation.Step source) world localResources post;
    ⊢ (Input (Activation.Step source) world localResources p -∗ |==>
      Request (Activation.Step source) world localResources ext site sim p) -∗ sim p :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.close_returning table frame

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External
