module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Rules
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Protected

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

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded
