module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Rules
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Protected
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.TargetOnly

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded

open OpenCall (Program ScalarRel seq)
open CallResource (Ensures Payload)
open TagView.Mixed (PrivateSeparated PublicAliasesDisabled)
open Iris Iris.BI

section Rules

variable {GF : BundledGFunctors} {Phase : Type}
variable {targetStep sourceStep : Step} {world localResources post : Assertion GF Phase}
variable {p : Position Phase}

local bi (IProp GF)

/-- Unfold the Iris OFE fixpoint by one layer at the given slot and postcondition. -/
theorem unfold_sim :
    Sim targetStep sourceStep world localResources post p ⊣⊢
      body targetStep sourceStep world localResources post
        (Sim targetStep sourceStep world localResources post) p :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.unfold_sim

/-- Unfold the inner BI least fixpoint with the outer continuation held fixed. -/
theorem unfold_least {rec : Assertion GF Phase} :
    body targetStep sourceStep world localResources post rec p ⊣⊢
      (Input sourceStep world localResources p -∗ |==>
        Outcome targetStep sourceStep world localResources post rec p) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.unfold_least

/-- Eliminate the inner fixpoint into any pre-fixed Iris assertion. -/
theorem least_iter {rec inv : Assertion GF Phase} :
    ⊢ □ (∀ q, layer targetStep sourceStep world localResources post rec inv q -∗ inv q) -∗
      ∀ q, body targetStep sourceStep world localResources post rec q -∗ inv q :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.least_iter

/-- Use the handler for the supplied physical target selection. -/
theorem select_actual {handle : Example18.Pool → IProp GF} {next : Example18.Pool}
    (actual : Concurrent.PoolStep targetStep p.target p.slot next) :
    ⊢ Select targetStep p handle ==∗ handle next :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.select_actual actual

/-- Apply the least judgment to the actual input and open its two outcomes. -/
theorem open_least {rec : Assertion GF Phase} :
    ⊢ body targetStep sourceStep world localResources post rec p ∗
        Input sourceStep world localResources p ==∗
      Outcome targetStep sourceStep world localResources post rec p :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.open_least

/-- At a target with no selection, only the zero-step postcondition is possible. -/
theorem least_stuck_post {rec : Assertion GF Phase}
    (stuck : ∀ next, ¬ Concurrent.PoolStep targetStep p.target p.slot next) :
    ⊢ body targetStep sourceStep world localResources post rec p ∗
        Input sourceStep world localResources p ==∗ world p ∗ post p :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.least_stuck_post stuck

/-- Establish the local postcondition with zero steps in the least layer. -/
theorem least_zero {rec : Assertion GF Phase} :
    ⊢ (Input sourceStep world localResources p -∗ |==> (world p ∗ post p)) -∗
      body targetStep sourceStep world localResources post rec p :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.least_zero

/-- Introduce an actual target-only step whose continuation stays in the least layer. -/
theorem least_target {rec : Assertion GF Phase} :
    ⊢ (Input sourceStep world localResources p -∗ |==>
        Select targetStep p (TargetOnly sourceStep world localResources
          (body targetStep sourceStep world localResources post rec) p)) -∗
      body targetStep sourceStep world localResources post rec p :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.least_target

/-- Open the restored input and least continuation at the unchanged source pool. -/
theorem target_resume {rec : Assertion GF Phase} {next : Example18.Pool} :
    ⊢ TargetOnly sourceStep world localResources
        (body targetStep sourceStep world localResources post rec) p next ==∗
      ∃ phase : Phase, Outcome targetStep sourceStep world localResources post rec
        (p.after phase next p.source) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.target_resume

/-- Consume an anonymous target-only poison binding using the actual selected successor. -/
theorem least_poison {Phase : Type} {p : Position Phase} {program : Program} {sourceStep : Step}
    {world localResources post rec : Assertion GF Phase} {rest : Source.Expr}
    (found : p.target.threads[p.slot]? = some (.inl (seq (.val [.poison]) rest))) :
    let next := p.target.replace p.slot (asThread rest) p.target.state
    let after := p.after p.phase next p.source
    (Input sourceStep world localResources p ⊢ Input sourceStep world localResources after) →
    (body (Activation.Step program) sourceStep world localResources post rec after ⊢
      body (Activation.Step program) sourceStep world localResources post rec p) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.least_poison found

/-- Introduce a judgment through its physical paired-step branch. -/
theorem intro_step :
    ⊢ (Input sourceStep world localResources p -∗ |==>
        Advance targetStep sourceStep world localResources
          (Sim targetStep sourceStep world localResources post) p) -∗
      Sim targetStep sourceStep world localResources post p :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.intro_step

/-- Introduce a judgment by establishing its local postcondition and returning the world. -/
theorem intro_post :
    ⊢ (Input sourceStep world localResources p -∗ |==> (world p ∗ post p)) -∗
      Sim targetStep sourceStep world localResources post p :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.intro_post

/-- Use the restored world and resources to unfold the successor judgment under the same later. -/
theorem resume :
    ▷ (Input sourceStep world localResources p ∗ Sim targetStep sourceStep world localResources post p) ⊢
      ▷ |==> Outcome targetStep sourceStep world localResources post
        (Sim targetStep sourceStep world localResources post) p :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.resume

/-- Consume an actual target selection and expose the next unfolding under the guard. -/
theorem advance_resume {next : Example18.Pool}
    (targetPhysical : Concurrent.PoolStep targetStep p.target p.slot next) :
    ⊢ Advance targetStep sourceStep world localResources
        (Sim targetStep sourceStep world localResources post) p ==∗
      ∃ phase : Phase, ∃ back : Example18.Pool,
        ⌜Concurrent.PoolStep sourceStep p.source p.slot back⌝ ∗
        ▷ |==> Outcome targetStep sourceStep world localResources post
          (Sim targetStep sourceStep world localResources post) (p.after phase next back) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.advance_resume targetPhysical

end Rules

variable {GF : BundledGFunctors} [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]

local bi (IProp GF)

/-- Lift the physical one-byte protected write into an arbitrary guarded
continuation at the same slot and postcondition. -/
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
        ▷ (sim (Position.mk activePhase i next back))) -∗ (sim (Position.mk reservedPhase i t s)) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.protected_write targetAt sourceAt ensures separateT separateS post

/-- Compose a target-only anonymous binding with the protected paired write in the same judgment. -/
theorem protected_after_let {names : Names} {scalar : ScalarRel} {calls : CallResource.Table}
    {call : CallId} {payload : Payload} {kinds : TagView.Table} {mt ms : HeapView.Map}
    {loc : Location} {tag : Sparse.NumericTag} {targetOld sourceOld : Sparse.Scalar}
    {targetProgram sourceProgram : Program} {targetValue sourceValue : Int}
    {targetTail sourceTail : Source.Expr} {t s : Example18.Pool} {i : Nat}
    (targetAt : t.threads[i]? =
      some (.inl (seq (.val [.poison])
        (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer targetValue])) targetTail))))
    (sourceAt : s.threads[i]? =
      some (.inl (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer sourceValue])) sourceTail)))
    (ensures : Ensures payload tag loc)
    (separateT : PrivateSeparated kinds mt tag loc.1) (separateS : PrivateSeparated kinds ms tag loc.1)
    (post : Assertion GF WritePhase) :
    let redex := seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer targetValue])) targetTail;
    let mid := t.replace i (asThread redex) t.state;
    let reservedPhase : WritePhase := ⟨kinds, mt, ms, .reserved, targetOld, sourceOld⟩;
    let activePhase := reservedPhase.activate tag loc targetValue sourceValue;
    let world := writeWorld names scalar calls;
    let localResources := writerResources names call payload loc tag;
    let sim := Sim (Activation.Step targetProgram) (Activation.Step sourceProgram) world localResources post;
    ⊢ (∀ next : Example18.Pool, ∀ back : Example18.Pool,
        ⌜Resumed i (seq (.val [.poison]) targetTail) mid next ∧
          Resumed i (seq (.val [.poison]) sourceTail) s back ∧
          PublicAliasesDisabled kinds mt loc next.state ∧ PublicAliasesDisabled kinds ms loc back.state⌝ -∗
        ▷ (sim (Position.mk activePhase i next back))) -∗ (sim (Position.mk reservedPhase i t s)) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.protected_after_let targetAt sourceAt ensures separateT separateS post

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded
