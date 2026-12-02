module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Public.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Suffix.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource (Fragment)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation (init_empty World)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite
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
      Interp (GF := GF) names targetProgram sourceProgram scalar Maps.empty Sparse.empty Sparse.empty := by
  imod (CallResource.Simulation.Program.init (GF := GF) targetProgram sourceProgram) with ⟨%programs, tables⟩
  imod (init_empty (GF := GF) scalar) with ⟨%borrow, world⟩
  imod (CallResource.Public.init (GF := GF) borrow.calls Sparse.empty Sparse.empty) with ⟨%publicCalls, calls⟩
  imod (Taint.init (GF := GF) Sparse.empty) with ⟨%taint, registry⟩
  imodintro
  iexists ⟨programs, borrow, publicCalls, taint⟩
  simp only [Interp, Maps.empty]
  iframe tables world calls registry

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
          CallResource.Public.Token names.publicCalls c ∗ frame) := by
  let registry := fun (t s : Sparse.State) =>
    iprop(CallResource.Public.InterpAt (GF := GF) names.publicCalls names.borrow.calls maps.publicCalls t s ∗
    Taint.InterpAt names.taint maps.taint s ∗ CallResource.Public.Token names.publicCalls c ∗ frame)
  let post := fun (t s : Sparse.State) => iprop(registry t s ∗ ⌜CallResource.Public.Dead t s c⌝)
  have release (next back : Sparse.State)
      (actual : SuffixStep t (exit c) (.inl afterExit) next)
      (matched : SuffixStep s (exit c) (.inl afterExit) back) :
      ⊢ registry t s ==∗ Fragment names.borrow.calls c ∅ ∗ post next back := by
    dsimp only [registry, post]
    iintro ⟨calls, taint, #token, frame⟩
    ihave ⟨call, calls, %dead⟩ := CallResource.Public.take_closed actual matched issuedT issuedS $$ calls token
    ihave taint := Taint.transport_at (.close (suffix_step_exit_iff.mp matched) shape) $$ taint
    imodintro
    iframe call calls taint token frame %dead
  iunfold Interp
  rw [singleton, noTargetViews, noSourceViews]
  iintro ⟨⟨#programs, world, calls, taint⟩, #token, frame⟩
  have close := CallResource.Simulation.Cleanup.close_with names.borrow (scalar := scalar) (kinds := maps.tags) cover shape (registry t s) post release
  dsimp only [registry, post, CallResource.Simulation.Cleanup.PublicWorld] at close
  imod close $$ [$world $calls $taint $token $frame] with ⟨%progress, continuation⟩
  imodintro
  isplitr
  · exact pure_intro progress
  iintro %next %out %actual
  imod continuation $$ %next %out %actual with ⟨%back, %edges, world, ⟨calls, taint, #token, frame⟩, %dead⟩
  imodintro
  iexists back
  iframe programs world calls taint token frame
  exact pure_intro ⟨edges.1, edges.2.1, dead⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite
