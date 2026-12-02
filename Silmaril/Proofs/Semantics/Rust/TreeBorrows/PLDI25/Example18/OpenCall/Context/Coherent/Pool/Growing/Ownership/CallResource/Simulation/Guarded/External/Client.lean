module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Thms

import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Defs

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (Program Function callExpr ScalarRel seq)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External
open TagView.Mixed (PrivateSeparated)
open Iris Iris.BI ProofMode

variable {GF : BundledGFunctors}

local bi (IProp GF)

@[expose] def identitySite (name : String) : Site :=
  ⟨name, some "returned", .var "returned", .var "returned"⟩

@[expose] def g : Site := identitySite "g"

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

/-- A named caller let observes both returns and still owns the protecting call. -/
@[expose] def liveReturn (ext : ResultRel GF) (localResources : Assertion GF WritePhase)
    (call : CallId) (tag : Sparse.NumericTag) (loc : Location) : Assertion GF WritePhase :=
  fun p => iprop(∃ rt : Source.Result, ∃ rs : Source.Result,
    ⌜p.target.threads[p.slot]? = some (.inr rt) ∧ p.source.threads[p.slot]? = some (.inr rs) ∧
      CallResource.ProtectedAt p.target.state call tag loc ∧
      CallResource.ProtectedAt p.source.state call tag loc⌝ ∗
    ext p.slot rt rs ∗ localResources p)

private theorem identity_resume {names : Names} {scalar : ScalarRel} {calls : CallResource.Table}
    {call : CallId} {payload : CallResource.Payload} {loc : Location} {tag : Sparse.NumericTag}
    {target source : Program} (name : String) (slot : Nat)
    (ensures : CallResource.Ensures payload tag loc) :
    let world := writeWorld (GF := GF) names scalar calls;
    let localResources := writerResources (GF := GF) names call payload loc tag;
    let ext := publicResult (GF := GF) names.tags;
    let post := liveReturn ext localResources call tag loc;
    ⊢ Resume ext (identitySite name) slot
      (Sim (Activation.Step target) (Activation.Step source) world localResources post) := by
  intro world localResources ext post
  let frame : CodeFrame world localResources := write_frame names scalar calls call payload loc tag
  iapply (resume_let (site := identitySite name) (slot := slot) (post := post) frame)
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
  · dsimp only [post, liveReturn, localResources]
    iexists rt, rs
    iunfold writerResources
    iframe call writer
    isplitr [relation]
    · ipureintro
      have result (r : Source.Result) : asThread r.toExpr = .inr r := by cases r <;> rfl
      have bind (r : Source.Result) :
          (Expr.var "returned" : Source.Expr).bindResult (some "returned") r = r.toExpr := by
        simp [Expr.bindResult, Expr.subst]
      dsimp only [Site.bound, replaceCode, Position.after, Concurrent.Pool.replace, identitySite]
      rw [bind, bind, result, result, sameSlot]
      exact ⟨List.getElem?_set_self (List.getElem?_eq_some_iff.mp atT).1,
        List.getElem?_set_self (List.getElem?_eq_some_iff.mp atS).1, access.2.1, access.2.2⟩
    · dsimp only [Site.bound, replaceCode, Position.after]
      rw [sameSlot]
      iexact relation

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
    let post := liveReturn ext localResources call tag loc;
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
  · dsimp only [sim, world, localResources, ext, post, g]
    iapply identity_resume (names := names) (scalar := scalar) (calls := calls)
      (call := call) (target := target) (source := source) "g" p.slot ensures

/-- This installed body performs the certified store and returns its actual argument. -/
@[expose] def storeThenReturn (parameter : String) (loc : Location) (tag : Sparse.NumericTag)
    (value : Int) : Function :=
  ⟨parameter, seq (Callee.store ⟨loc, tag, 1⟩ (.integer value)) (.var parameter)⟩

private theorem apply_storeThenReturn (x : String) (loc : Location) (tag : Sparse.NumericTag)
    (value : Int) (r : Source.Result) :
    (storeThenReturn x loc tag value).apply r =
      seq (Callee.store ⟨loc, tag, 1⟩ (.integer value)) r.toExpr := by
  simp [storeThenReturn, Function.apply, Callee.store, seq, Expr.subst]

/-- The body proof is uniform in the actual arguments and filled pools at the
Reserved phase. It spends one physical write pair and one inner binding pair. -/
theorem protected_store_body {names : Names} {scalar : ScalarRel} {calls : CallResource.Table}
    {call : CallId} {payload : CallResource.Payload} {loc : Location} {tag : Sparse.NumericTag}
    {target source : Program} {xt xs : String} {valueT valueS : Int} {site : Site} (slot : Nat)
    {kinds : TagView.Table} {mt ms : HeapView.Map} {oldT oldS : Sparse.Scalar}
    (ensures : CallResource.Ensures payload tag loc)
    (separateT : PrivateSeparated kinds mt tag loc.1) (separateS : PrivateSeparated kinds ms tag loc.1)
    (lookT : target site.name = some (storeThenReturn xt loc tag valueT))
    (lookS : source site.name = some (storeThenReturn xs loc tag valueS)) :
    let reserved : WritePhase := ⟨kinds, mt, ms, .reserved, oldT, oldS⟩;
    Installed target source (writeWorld (GF := GF) names scalar calls)
      (writerResources names call payload loc tag) (publicResult names.tags) site slot
      (fun q _ _ => q.phase = reserved) := by
  intro reserved fnS found
  cases Option.some.inj (lookS.symm.trans found)
  refine ⟨storeThenReturn xt loc tag valueT, lookT, ?_⟩
  intro p vt vs slotEq atCall admitted
  obtain ⟨phase, i, t, s⟩ := p
  change phase = reserved at admitted
  change i = slot at slotEq
  subst phase i
  rw [apply_storeThenReturn, apply_storeThenReturn]
  let et := seq (Callee.store ⟨loc, tag, 1⟩ (.integer valueT)) vt.toExpr
  let es := seq (Callee.store ⟨loc, tag, 1⟩ (.integer valueS)) vs.toExpr
  let p : Position WritePhase := ⟨reserved, slot, t, s⟩
  let entered := site.bodyAt p et es
  have siteAt : site.atRhs slot entered.target entered.source et es := by
    obtain ⟨atT, atS⟩ := atCall
    exact ⟨List.getElem?_set_self (List.getElem?_eq_some_iff.mp atT).1,
      List.getElem?_set_self (List.getElem?_eq_some_iff.mp atS).1⟩
  let localResources := writerResources (GF := GF) names call payload loc tag
  let world := writeWorld (GF := GF) names scalar calls
  let post := BodyResult (publicResult (GF := GF) names.tags) site slot localResources
  let frame : CodeFrame world localResources := write_frame names scalar calls call payload loc tag
  iintro args
  dsimp only [entered, Site.bodyAt, replaceCode, Position.after, p] at *
  iapply (protected_body_write (names := names) (scalar := scalar) (calls := calls)
    (target := target) (source := source) siteAt ensures separateT separateS post) $$ [args]
  iintro %next %back %afterWrite
  inext
  let q : Position WritePhase := ⟨reserved.activate tag loc valueT valueS, slot, next, back⟩
  iapply (bind_body_let (target := target) (source := source) (post := post) (p := q) (site := site)
    (rt := .val [.poison]) (rs := .val [.poison]) (binder := none) afterWrite frame) $$ [args]
  inext
  let returned := site.bodyAt q vt.toExpr vs.toExpr
  have resultAt : site.atRhs slot returned.target returned.source vt.toExpr vs.toExpr := by
    obtain ⟨atT, atS⟩ := afterWrite
    exact ⟨List.getElem?_set_self (List.getElem?_eq_some_iff.mp atT).1,
      List.getElem?_set_self (List.getElem?_eq_some_iff.mp atS).1⟩
  dsimp only [post, Expr.bindResult, Option.elim] at *
  iapply (return_body (target := target) (source := source) (world := world)
    (localResources := localResources) (ext := publicResult names.tags) (slot := slot)
    (p := returned) rfl resultAt) $$ args

/-- Close the protected f call with actual paired store bodies and resume the named caller. -/
theorem protected_f_store_return {names : Names} {scalar : ScalarRel} {calls : CallResource.Table}
    {call : CallId} {payload : CallResource.Payload} {loc publicLoc : Location}
    {tag publicTag : Sparse.NumericTag} {target source : Program} {xt xs : String}
    {kinds : TagView.Table} {mt ms : HeapView.Map} {oldT oldS : Sparse.Scalar}
    {p : Position WritePhase}
    (ensures : CallResource.Ensures payload tag loc)
    (separateT : PrivateSeparated kinds mt tag loc.1) (separateS : PrivateSeparated kinds ms tag loc.1)
    (phase : p.phase = ⟨kinds, mt, ms, .reserved, oldT, oldS⟩)
    (lookT : target "f" = some (storeThenReturn xt loc tag 0))
    (lookS : source "f" = some (storeThenReturn xs loc tag 10))
    (atCall : (identitySite "f").callAt p (.val [.pointer publicLoc publicTag])
      (.val [.pointer publicLoc publicTag])) :
    let world := writeWorld (GF := GF) names scalar calls;
    let resources := writerResources (GF := GF) names call payload loc tag;
    let ext := publicResult (GF := GF) names.tags;
    ⊢ TagView.Fragment names.tags publicTag .publicTag -∗
      Sim (Activation.Step target) (Activation.Step source) world resources (liveReturn ext resources call tag loc) p := by
  intro world resources ext
  let post := liveReturn ext resources call tag loc
  let frame : CodeFrame world resources := write_frame names scalar calls call payload loc tag
  let sim := Sim (Activation.Step target) (Activation.Step source) world resources post
  have table := protected_store_body (GF := GF) (names := names) (scalar := scalar) (calls := calls)
    (call := call) (site := identitySite "f") p.slot (oldT := oldT) (oldS := oldS)
    ensures separateT separateS lookT lookS
  iintro publicTag
  iapply (close_installed (p := p) (post := post) table frame)
  iintro input
  iapply expose_call_where (p := p) (phase := p.phase) (ready := p.source) (sim := sim) (ext := ext)
    atCall phase replay_refl bupd_intro $$ [$input publicTag]
  isplitl [publicTag]
  · dsimp only [ext, publicResult, publicValues, publicScalar]
    iframe publicTag
    exact pure_intro (by trivial)
  · dsimp only [sim, world, resources, ext, post]
    iapply identity_resume (names := names) (scalar := scalar) (calls := calls)
      (call := call) (target := target) (source := source) "f" p.slot ensures

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External
