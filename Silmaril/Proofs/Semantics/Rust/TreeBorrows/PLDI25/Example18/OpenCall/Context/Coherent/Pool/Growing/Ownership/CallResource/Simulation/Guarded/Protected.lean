module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Rules

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (Program ScalarRel seq)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource (Ensures Payload)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded
open TagView.Mixed (PrivateSeparated PublicAliasesDisabled)
open Iris Iris.BI ProofMode

variable {GF : BundledGFunctors} [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]

local bi (IProp GF)

theorem protected_write {names : Names} {scalar : ScalarRel} {calls : CallResource.Table}
    {call : CallId} {payload : Payload} {kinds : TagView.Table} {mt ms : HeapView.Map}
    {loc : Location} {tag : Sparse.NumericTag} {targetOld sourceOld : Sparse.Scalar}
    {targetProgram sourceProgram : Program} {targetValue sourceValue : Int}
    {targetTail sourceTail : Source.Expr} {t s : Example18.Pool} {i : Nat}
    (targetAt : t.threads[i]? =
      some (.inl (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer targetValue])) targetTail)))
    (sourceAt : s.threads[i]? =
      some (.inl (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer sourceValue])) sourceTail)))
    (ensures : Ensures payload tag loc)
    (separateT : PrivateSeparated kinds mt tag loc.1) (separateS : PrivateSeparated kinds ms tag loc.1)
    (post : Assertion GF WritePhase) :
    let reservedPhase : WritePhase := ⟨kinds, mt, ms, .reserved, targetOld, sourceOld⟩;
    let activePhase := reservedPhase.activate tag loc targetValue sourceValue;
    let world := writeWorld names scalar calls;
    let localResources := writerResources names call payload loc tag;
    let sim := Sim (Activation.Step targetProgram) (Activation.Step sourceProgram) world localResources post;
    ⊢ (∀ next : Example18.Pool, ∀ back : Example18.Pool,
        ⌜Resumed i (seq (.val [.poison]) targetTail) t next ∧
          Resumed i (seq (.val [.poison]) sourceTail) s back ∧
          PublicAliasesDisabled kinds mt loc next.state ∧ PublicAliasesDisabled kinds ms loc back.state⌝ -∗
        ▷ (sim (Position.mk activePhase i next back))) -∗ (sim (Position.mk reservedPhase i t s)) := by
  intro reservedPhase activePhase world localResources sim
  dsimp only [sim, world, localResources]
  iintro continuation
  iapply intro_step
  iintro input
  iunfold Input at input
  icases input with ⟨%current, world, owned⟩
  iunfold writeWorld at world
  iunfold writerResources at owned
  icases owned with ⟨call, writer⟩
  imod selected_write (targetProgram := targetProgram) current.1 .refl targetAt sourceAt
    ensures separateT separateS _ $$ [$world $call $writer $continuation] with ⟨progress, handle⟩
  imodintro
  iunfold Advance
  iunfold Select
  isplitl [progress]
  · iexact progress
  · iintro %next %targetPhysical
    imod handle $$ %next %targetPhysical with ⟨%back, %matched, world, call, writer, continuation⟩
    have nextSafe : Concurrent.PoolSafe (Activation.Step sourceProgram) back := by
      intro _ _ reach _ _ found
      exact current.1 (.cons matched.1 reach) found
    have targetLookup : (next.threads[i]?).isSome = true := by simp [matched.2.1.selected]
    have sourceLookup : (back.threads[i]?).isSome = true := by simp [matched.2.2.1.selected]
    ihave laterSim := continuation $$ %next %back %matched.2
    imodintro
    iunfold Matched
    iexists activePhase, back
    isplitr [world call writer laterSim]
    · ipureintro
      exact matched.1
    · inext
      isplitr [laterSim]
      · iunfold Input
        iunfold writeWorld
        iunfold writerResources
        dsimp only [Position.after, activePhase, WritePhase.activate, reservedPhase]
        iframe world call writer
        ipureintro
        exact ⟨nextSafe, targetLookup, sourceLookup⟩
      · dsimp only [Position.after]
        iexact laterSim

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded
