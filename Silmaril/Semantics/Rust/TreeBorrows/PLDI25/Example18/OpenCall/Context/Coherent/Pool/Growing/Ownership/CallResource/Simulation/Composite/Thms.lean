module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Restore

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite

open Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Iris Iris.BI
open ProtectorEnd (EndPlan ActivatedExit)

attribute [local instance] lexOrd

variable {GF : BundledGFunctors} [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]
  [CallResource.Simulation.Program.Resource GF] [CallResource.Public.Resource GF] [Taint.Resource GF]
local bi (IProp GF)

/-- Allocate the four components once from the actual empty physical states
and the two finite tables used by installed dispatch. -/
theorem init (targetProgram sourceProgram : CallResource.Simulation.Program.Table) (scalar : OpenCall.ScalarRel) :
    ⊢ |==> ∃ names : Names,
      Interp (GF := GF) names targetProgram sourceProgram scalar Maps.empty Sparse.empty Sparse.empty :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.init targetProgram sourceProgram scalar

/-- At every actual activated target close, match a physical source close,
consume the registered full empty fragment once, and restore the composite. -/
theorem end_call (names : Names) {targetProgram sourceProgram : CallResource.Simulation.Program.Table}
    {scalar : OpenCall.ScalarRel} {maps : Maps} {t s : Sparse.State}
    {c : CallId} {plan : EndPlan} {writer : Block → Int → Option Tag}
    (singleton : maps.calls = CallResource.Simulation.Cleanup.callEntry c ∅)
    (noTargetViews : maps.target = ∅) (noSourceViews : maps.source = ∅)
    (cover : plan.Covers s.blocks c)
    (shape : ∀ b tree, s.blocks b = some tree → ∀ off,
      ActivatedExit (tree.map (Sparse.Item.project off)) s.calls c (writer b off))
    (issuedT : c < t.nextCall) (issuedS : c < s.nextCall) (frame : IProp GF) :
    ⊢ Interp names targetProgram sourceProgram scalar maps t s ∗ CallResource.Public.Token names.publicCalls c ∗ frame ==∗
      ⌜∃ next, SuffixStep t (exit c) (.inl afterExit) next⌝ ∗
      (∀ next : Sparse.State, ∀ out : Thread, ⌜SuffixStep t (exit c) out next⌝ -∗ |==>
        ∃ back : Sparse.State,
          ⌜out = .inl afterExit ∧ SuffixStep s (exit c) (.inl afterExit) back ∧ CallResource.Public.Dead next back c⌝ ∗
          Interp names targetProgram sourceProgram scalar { maps with calls := ∅ } next back ∗
          CallResource.Public.Token names.publicCalls c ∗ frame) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.end_call names singleton noTargetViews noSourceViews cover shape issuedT issuedS frame

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite
