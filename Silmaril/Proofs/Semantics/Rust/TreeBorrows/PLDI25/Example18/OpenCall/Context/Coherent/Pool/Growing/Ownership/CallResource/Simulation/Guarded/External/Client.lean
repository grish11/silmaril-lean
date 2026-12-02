module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (Program Function callExpr ScalarRel)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External
open Iris Iris.BI ProofMode

variable {GF : BundledGFunctors}

local bi (IProp GF)

@[expose] def g : Site := ⟨"g", some "returned", .var "returned", .var "returned"⟩

private theorem identity_returning {target source : Program} {site : Site} {i : Nat}
    (ext : ResultRel GF) {xt xs : String}
    (lookT : target site.name = some ⟨xt, .var xt⟩)
    (lookS : source site.name = some ⟨xs, .var xs⟩) :
    Returning target source ext site i := by
  intro fnS found
  cases Option.some.inj (lookS.symm.trans found)
  refine ⟨⟨xt, .var xt⟩, lookT, ?_⟩
  intro vt vs
  iintro arguments
  iexists vt, vs
  iframe arguments
  ipureintro
  simp [Function.apply, Expr.subst]

variable [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]

private theorem write_frame (names : Names) (scalar : ScalarRel) (calls : CallResource.Table)
    (call : CallId) (payload : CallResource.Payload) (loc : Location) (tag : Sparse.NumericTag) :
    CodeFrame (writeWorld (GF := GF) names scalar calls) (writerResources names call payload loc tag) :=
  fun _ _ _ => .rfl

/-- Physically dispatch identity bodies with different binder names and
return the public result through the caller's named let. Retain the live
call fragment and private writer bundle in the postcondition. -/
theorem protected_g_identity {names : Names} {scalar : ScalarRel} {calls : CallResource.Table}
    {call : CallId} {payload : CallResource.Payload} {loc publicLoc : Location}
    {tag publicTag : Sparse.NumericTag} {target source : Program} {xt xs : String}
    {p : Position WritePhase}
    (ensures : CallResource.Ensures payload tag loc)
    (lookT : target "g" = some ⟨xt, .var xt⟩)
    (lookS : source "g" = some ⟨xs, .var xs⟩)
    (atCall : g.atRhs p.slot p.target p.source
      (callExpr "g" (.val [.pointer publicLoc publicTag]))
      (callExpr "g" (.val [.pointer publicLoc publicTag]))) :
    let world := writeWorld (GF := GF) names scalar calls;
    let localResources := writerResources (GF := GF) names call payload loc tag;
    let ext := publicResult (GF := GF) names.tags;
    let post : Assertion GF WritePhase := fun q => iprop(∃ rt : Source.Result, ∃ rs : Source.Result,
      ⌜q.target.threads[q.slot]? = some (.inr rt) ∧ q.source.threads[q.slot]? = some (.inr rs) ∧
        CallResource.ProtectedAt q.target.state call tag loc ∧
        CallResource.ProtectedAt q.source.state call tag loc⌝ ∗
      ext q.slot rt rs ∗ localResources q);
    ⊢ TagView.Fragment names.tags publicTag .publicTag -∗
      Sim (Activation.Step target) (Activation.Step source) world localResources post p := by
  intro world localResources ext post
  let frame : CodeFrame world localResources := write_frame names scalar calls call payload loc tag
  let sim := Sim (Activation.Step target) (Activation.Step source) world localResources post
  have table := identity_returning (i := p.slot) (site := g) ext lookT lookS
  iintro publicTag
  iapply (close_returning (p := p) (post := post) table frame)
  iintro input
  iapply expose_call (p := p) (phase := p.phase) (sim := sim) (ext := ext)
    atCall replay_refl bupd_intro $$ [$input publicTag]
  isplitl [publicTag]
  · dsimp only [ext, publicResult, publicValues, publicScalar]
    iframe publicTag
    exact pure_intro (by trivial)
  · iapply (resume_let (site := g) (slot := p.slot) (post := post) frame)
    iintro %q %rt %rs %atReturn relation
    obtain ⟨sameSlot, atT, atS⟩ := atReturn
    inext
    iapply intro_post
    iintro input
    iunfold Input at input
    icases input with ⟨_, state, resources⟩
    dsimp only [world, localResources] at *
    iunfold writeWorld at state
    iunfold World at state
    icases state with ⟨related, authority, views⟩
    iunfold writerResources at resources
    icases resources with ⟨call, writer⟩
    ihave ⟨%access, authority, call⟩ := CallResource.ensuring_access ensures $$ [$authority $call]
    imodintro
    isplitl [related authority views]
    · iunfold writeWorld
      iunfold World
      iframe related authority views
    · dsimp only [post, localResources]
      iexists rt, rs
      iunfold writerResources
      iframe call writer
      isplitr [relation]
      · ipureintro
        have result (r : Source.Result) : asThread r.toExpr = .inr r := by cases r <;> rfl
        have left (r : Source.Result) : g.targetTail.bindResult g.binder r = r.toExpr := by
          simp [g, Expr.bindResult, Expr.subst]
        have right (r : Source.Result) : g.sourceTail.bindResult g.binder r = r.toExpr := by
          simp [g, Expr.bindResult, Expr.subst]
        dsimp only [Site.bound, replaceCode, Position.after, Concurrent.Pool.replace]
        rw [left, right, result, result, sameSlot]
        exact ⟨List.getElem?_set_self (List.getElem?_eq_some_iff.mp atT).1,
          List.getElem?_set_self (List.getElem?_eq_some_iff.mp atS).1, access.2.1, access.2.2⟩
      · dsimp only [Site.bound, replaceCode, Position.after]
        rw [sameSlot]
        iexact relation

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External
