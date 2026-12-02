module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicHeap.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicScalar.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Sparse.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation (World heapletProjection callProjection)
open Iris Iris.BI

attribute [local instance] lexOrd

private theorem read_item {p : Sparse.Place} {calls : List CallId} {tree : Sparse.Tree}
    (stable : Materialized p calls tree) {item : Sparse.Item} (mem : item ∈ tree) :
    item.read calls (Sparse.tagPath (tree.map Sparse.Item.info) p.tag) p.offsets = some item := by
  have all : p.offsets.all (fun off =>
      (item.readAt calls (Sparse.tagPath (tree.map Sparse.Item.info) p.tag) off).isSome) = true := by
    apply List.all_eq_true.mpr
    intro off inside
    obtain ⟨entry, _, read⟩ := stable item mem off inside
    simp [read]
  simp only [Sparse.Item.read, all, ite_true, Option.some.injEq]
  congr 1
  funext off
  by_cases inside : off ∈ p.offsets
  · obtain ⟨entry, old, read⟩ := stable item mem off inside
    simp only [inside, ite_true, read, old]
  · simp [inside]

theorem read_blocks {p : Sparse.Place} {blocks : Sparse.Blocks} {calls : List CallId}
    {tree : Sparse.Tree} (found : blocks p.location.1 = some tree)
    (present : (tree.map Sparse.Item.info).any (fun info => info.tag == p.tag) = true)
    (stable : Materialized p calls tree) :
    blocks.read calls p = some blocks := by
  have mapped : tree.mapM (fun item =>
      item.read calls (Sparse.tagPath (tree.map Sparse.Item.info) p.tag) p.offsets) = some tree := by
    apply List.mapM_eq_some_iff_forall₂.mpr
    have go (items : Sparse.Tree) (sub : ∀ item ∈ items, item ∈ tree) :
        List.Forall₂ (fun item next =>
          item.read calls (Sparse.tagPath (tree.map Sparse.Item.info) p.tag) p.offsets = some next)
          items items := by
      induction items with
      | nil => exact .nil
      | cons item rest ih =>
        exact .cons (read_item stable (sub item List.mem_cons_self))
          (ih (fun child mem => sub child (List.mem_cons_of_mem _ mem)))
    exact go tree (fun _ mem => mem)
  unfold Sparse.Blocks.read
  simp only [found, bind, Option.bind_some, present, ite_true, mapped, Option.pure_def, Option.some.injEq]
  funext b
  by_cases same : b = p.location.1
  · subst b
    simp [found]
  · simp [same]

private theorem tag_present {p : Sparse.Place} {blocks next : Sparse.Blocks} {calls : List CallId}
    {tree : Sparse.Tree} (found : blocks p.location.1 = some tree)
    (read : blocks.read calls p = some next) :
    (tree.map Sparse.Item.info).any (fun info => info.tag == p.tag) = true := by
  unfold Sparse.Blocks.read at read
  simp only [found, bind, Option.bind_some] at read
  split at read
  · assumption
  · contradiction

variable {GF : BundledGFunctors} [TagView.Resource GF] [CallResource.Public.Resource GF]
local bi (IProp GF)

theorem read_range {tags publicCalls : GName} {view : HeapletView} {owners : CallMap}
    {t s : Sparse.State} {locs : List Location} {vt : Sparse.Value}
    (publicAt : ∀ loc ∈ locs, ¬ view.privateAt owners loc)
    (read : locs.mapM t.heap = some vt) :
    PublicHeap.Related (GF := GF) tags publicCalls view owners t s ⊢
      ∃ vs : Sparse.Value, ⌜locs.mapM s.heap = some vs⌝ ∗ Results tags publicCalls vt vs := by
  induction locs generalizing vt with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at read
    subst vt
    iintro _
    iexists []
    iunfold Results
    isplit
    · exact pure_intro rfl
    · itrivial
  | cons loc rest ih =>
    cases atTarget : t.heap loc with
    | none => simp [List.mapM_cons, atTarget] at read
    | some byte =>
      cases atRest : rest.mapM t.heap with
      | none => simp [List.mapM_cons, atTarget, atRest] at read
      | some tail =>
        simp [List.mapM_cons, atTarget, atRest] at read
        subst vt
        iintro #heap
        ihave #atByte := (PublicHeap.at_public (GF := GF) (tags := tags) (publicCalls := publicCalls)
          (s := s) (view := view) (owners := owners) (by simp [atTarget])
          (publicAt loc List.mem_cons_self)) $$ heap
        ihave ⟨%actual, %sourceAt, #related⟩ := PublicScalar.read_at atTarget $$ atByte
        ihave ⟨%suffix, %sourceRest, restRelated⟩ := ih
          (fun loc mem => publicAt loc (List.mem_cons_of_mem _ mem)) atRest $$ heap
        iexists actual :: suffix
        iunfold Results
        iframe related restRelated
        exact pure_intro (by simp [List.mapM_cons, sourceAt.1, sourceRest])

variable [CallResource.Resource GF] [HeapView.Resource GF]
  [CallResource.Simulation.Program.Resource GF] [Taint.Resource GF]

theorem match_copy (names : Names)
    {targetProgram sourceProgram : CallResource.Simulation.Program.Table}
    {scalar : OpenCall.ScalarRel} {maps : Maps} {t s next : Sparse.State}
    {p : Sparse.Place} {tree : Sparse.Tree} {vt : Sparse.Value}
    (positive : p.size ≠ 0) (found : t.blocks p.location.1 = some tree)
    (common : s.blocks p.location.1 = some tree)
    (stable : Materialized p t.calls tree) (publicAt : PublicRange maps s p)
    (actual : t.copy p = some (vt, next)) (frame : IProp GF) :
    ⊢ WithPublicHeap names targetProgram sourceProgram scalar maps t s ∗ frame -∗
      ∃ vs : Sparse.Value,
        ⌜s.copy p = some (vs, s) ∧ next = t⌝ ∗
        WithPublicHeap names targetProgram sourceProgram scalar maps next s ∗
        Results names.borrow.tags names.publicCalls vt vs ∗ frame := by
  obtain ⟨scan, newBlocks, read, rfl⟩ := (Sparse.State.copy_positive_iff _ _ _ _ positive).mp actual
  have present := tag_present found read
  have targetRead := read_blocks found present stable
  cases (read.symm.trans targetRead : some newBlocks = some t.blocks)
  simp only [WithPublicHeap, Interp, World]
  iintro ⟨⟨⟨#programs, ⟨%state, calls, views⟩, publicCalls, taint⟩, #heap⟩, frame⟩
  ihave ⟨%vs, %scanSource, results⟩ := read_range (GF := GF)
    (tags := names.borrow.tags) (publicCalls := names.publicCalls) publicAt scan $$ heap
  have sourceRead := read_blocks common present (state.calls.symm ▸ stable)
  have sourceCopy : s.copy p = some (vs, s) :=
    (Sparse.State.copy_positive_iff _ _ _ _ positive).mpr ⟨scanSource, s.blocks, sourceRead, rfl⟩
  iexists vs
  iframe programs %state calls views publicCalls taint heap results frame
  exact pure_intro ⟨sourceCopy, trivial⟩

theorem match_primitive (names : Names)
    {targetProgram sourceProgram : CallResource.Simulation.Program.Table}
    {scalar : OpenCall.ScalarRel} {maps : Maps} {t s next : Sparse.State}
    {p : Sparse.Place} {tree : Sparse.Tree} {out : Source.Expr} {spawned : List Source.Expr}
    {ht hs : Source.HeadRelation} (boundT : Source.HeadBounds ht) (boundS : Source.HeadBounds hs)
    (positive : p.size ≠ 0) (found : t.blocks p.location.1 = some tree)
    (common : s.blocks p.location.1 = some tree)
    (stable : Materialized p t.calls tree) (publicAt : PublicRange maps s p)
    (actual : Source.PrimStep ht (.copy (.place p)) t out next spawned) (frame : IProp GF) :
    ⊢ WithPublicHeap names targetProgram sourceProgram scalar maps t s ∗ frame -∗
      ∃ vt : Sparse.Value, ∃ vs : Sparse.Value,
        ⌜out = .val vt ∧ spawned = [] ∧ next = t ∧
          Source.PrimStep hs (.copy (.place p)) s (.val vs) s []⌝ ∗
        WithPublicHeap names targetProgram sourceProgram scalar maps next s ∗
        Results names.borrow.tags names.publicCalls vt vs ∗ frame := by
  obtain ⟨vt, physical, rfl, rfl⟩ := (Source.prim_step_copy_iff boundT _ _ _ _ _).mp actual
  iintro H
  ihave ⟨%vs, %matched, world, results, frame⟩ :=
    match_copy names positive found common stable publicAt physical frame $$ H
  have source := (Source.prim_step_copy_iff boundS p s s (.val vs) []).mpr ⟨vs, matched.1, rfl, rfl⟩
  iexists vt, vs
  iframe world results frame
  exact pure_intro ⟨rfl, rfl, matched.2, source⟩

theorem match_pointer (names : Names)
    {targetProgram sourceProgram : CallResource.Simulation.Program.Table}
    {scalar : OpenCall.ScalarRel} {maps : Maps} {t s next : Sparse.State}
    {p q : Sparse.Place} {tree : Sparse.Tree} {out : Source.Expr} {spawned : List Source.Expr}
    {ht hs : Source.HeadRelation} (boundT : Source.HeadBounds ht) (boundS : Source.HeadBounds hs)
    (size : q.size = p.size) (positive : p.size ≠ 0) (found : t.blocks p.location.1 = some tree)
    (common : s.blocks p.location.1 = some tree)
    (stable : Materialized p t.calls tree) (publicAt : PublicRange maps s p)
    (actual : Source.PrimStep ht (.copy (.place q)) t out next spawned) (frame : IProp GF) :
    ⊢ WithPublicHeap names targetProgram sourceProgram scalar maps t s ∗
      PublicScalar.Related names.borrow.tags names.publicCalls
        (.pointer q.location q.tag) (.pointer p.location p.tag) ∗ frame -∗
      ∃ vt : Sparse.Value, ∃ vs : Sparse.Value,
        ⌜out = .val vt ∧ spawned = [] ∧ next = t ∧
          Source.PrimStep hs (.copy (.place p)) s (.val vs) s []⌝ ∗
        WithPublicHeap names targetProgram sourceProgram scalar maps next s ∗
        Results names.borrow.tags names.publicCalls vt vs ∗ frame := by
  iintro ⟨world, #pointer, frame⟩
  ihave ⟨%same, _⟩ := PublicScalar.pointer_source $$ pointer
  have samePlace : q = p := by
    cases p
    cases q
    cases same
    cases size
    rfl
  subst q
  iapply (match_primitive names boundT boundS positive found common stable publicAt actual frame) $$
    [$world $frame]

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy
