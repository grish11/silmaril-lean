module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Defs

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (Program seq)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded
open Iris Iris.OFE Iris.BI ProofMode

variable {GF : BundledGFunctors} {Phase : Type}
variable {targetStep sourceStep : Step} {world localResources post : Assertion GF Phase}
variable {p : Position Phase}

local bi (IProp GF)

theorem unfold_sim :
    Sim targetStep sourceStep world localResources post p ⊣⊢
      body targetStep sourceStep world localResources post
        (Sim targetStep sourceStep world localResources post) p := by
  exact BI.equiv_iff.1 <| OFE.eq_dist_2 fun _ =>
    (fixpoint_unfold (body targetStep sourceStep world localResources post).toContractiveHom).dist p

theorem intro_step :
    ⊢ (Input sourceStep world localResources p -∗ |==>
        Advance targetStep sourceStep world localResources
          (Sim targetStep sourceStep world localResources post) p) -∗
      Sim targetStep sourceStep world localResources post p := by
  iintro step
  iapply unfold_sim.mpr
  iunfold body
  iintro input
  imod step $$ input with next
  imodintro
  iunfold Outcome
  iright
  iexact next

theorem intro_post :
    ⊢ (Input sourceStep world localResources p -∗ |==> (world p ∗ post p)) -∗
      Sim targetStep sourceStep world localResources post p := by
  iintro finish
  iapply unfold_sim.mpr
  iunfold body
  iintro input
  imod finish $$ input with result
  imodintro
  iunfold Outcome
  ileft
  iexact result

/-- The selected world and recursive assertion are used together when the
guard is opened. This lemma keeps the guard around the next unfolding. -/
theorem resume :
    ▷ (Input sourceStep world localResources p ∗ Sim targetStep sourceStep world localResources post p) ⊢
      ▷ |==> Outcome targetStep sourceStep world localResources post
        (Sim targetStep sourceStep world localResources post) p := by
  apply later_mono
  iintro ⟨input, sim⟩
  ihave opened := unfold_sim.mp $$ sim
  iunfold body at opened
  iapply opened $$ input

theorem advance_resume {next : Example18.Pool}
    (targetPhysical : Concurrent.PoolStep targetStep p.target p.slot next) :
    ⊢ Advance targetStep sourceStep world localResources
        (Sim targetStep sourceStep world localResources post) p ==∗
      ∃ phase : Phase, ∃ back : Example18.Pool,
        ⌜Concurrent.PoolStep sourceStep p.source p.slot back⌝ ∗
        ▷ |==> Outcome targetStep sourceStep world localResources post
          (Sim targetStep sourceStep world localResources post) (p.after phase next back) := by
  iintro advance
  iunfold Advance at advance
  icases advance with ⟨_, handle⟩
  imod handle $$ %next %targetPhysical with ⟨%phase, %back, %sourcePhysical, delayed⟩
  ihave continuation := resume $$ delayed
  imodintro
  iexists phase, back
  iframe continuation %sourcePhysical

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded
