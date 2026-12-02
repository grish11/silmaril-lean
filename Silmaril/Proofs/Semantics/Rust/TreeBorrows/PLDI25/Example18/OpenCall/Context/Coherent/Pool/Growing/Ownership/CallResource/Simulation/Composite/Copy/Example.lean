module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Example.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Public.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicHeap.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Sparse.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Example

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Example
open Iris Iris.BI Iris.Std.PartialMap

attribute [local instance] lexOrd

theorem trees_differ : (state true).blocks 1 ≠ (state false).blocks 1 := by
  intro eq
  have entries := congrArg (fun blocks : Option Sparse.Tree =>
    blocks.bind (fun items => items[1]?.bind (fun i => i.entries 0))) eq
  cases (show some (⟨.initialized, .reserved true⟩ : LazyPermission) =
    some ⟨.initialized, .reserved false⟩ from entries)

private theorem tree_related :
    ProtectedWrite.SparseTreeEqual [0] .forwards (tree true) (tree false) := by
  intro off
  refine ⟨rfl, ?_⟩
  intro a am b bm tag
  simp only [tree, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at am bm
  rcases am with rfl | rfl <;> rcases bm with rfl | rfl
  · exact ⟨rfl, .refl _⟩
  · cases tag
  · cases tag
  · refine ⟨rfl, ?_⟩
    by_cases inRange : off = 0 ∨ off = 1
    · simpa [Sparse.Item.project, Sparse.Item.effective, Sparse.ItemInfo.path, child, inRange] using
        (ProtectedWrite.PermEqUpTo.postProtector (calls := [0])
          (left := (tree true).map (Sparse.Item.project off))
          (right := (tree false).map (Sparse.Item.project off))
          (tag := [0, 1]) (protector := none) (direction := .forwards)
          .initialized true false rfl)
    · simp [Sparse.Item.project, Sparse.Item.effective, child, inRange]
      exact .refl _

private theorem block_rel : ProtectorEnd.BlocksEqual [0] (state true).blocks (state false).blocks := by
  intro b
  by_cases first : b = 1
  · subst b
    exact tree_related
  · by_cases other : b = 2
    · subst b
      intro off
      refine ⟨rfl, ?_⟩
      intro a am b bm _
      have ea : a = (Entry.Allocation.root 2).project off := by simpa using am
      have eb : b = (Entry.Allocation.root 2).project off := by simpa using bm
      subst a b
      exact ⟨rfl, .refl _⟩
    · simp [state, first, other, ProtectorEnd.BlockEqual]

private theorem covered {off : Int} (inside : off ∈ place.offsets) : off = 0 ∨ off = 1 := by
  simpa [place, Sparse.Place.offsets, List.range_succ] using inside

private theorem stable : Materialized place [0] (tree true) := by
  intro item member off inside
  have inRange := covered inside
  simp only [tree, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact ⟨⟨.initialized, .active⟩, by simp [root, inRange],
      by simp [root, Sparse.Item.readAt, Sparse.Item.effective, inRange]; rfl⟩
  · exact ⟨⟨.initialized, .reserved true⟩, by simp [child, inRange],
      by simp [child, Sparse.Item.readAt, Sparse.Item.effective, inRange]; rfl⟩

private theorem entries : ReadEntries place [0] (tree true) (tree false) := by
  intro a am b bm same off inside
  have inRange := covered inside
  simp only [tree, List.mem_cons, List.not_mem_nil, or_false] at am bm
  rcases am with rfl | rfl <;> rcases bm with rfl | rfl
  · exact ⟨⟨.initialized, .active⟩, by simp [root, inRange],
      by simpa [root, Sparse.Item.effective, inRange] using ReadEntry.same _⟩
  · cases same
  · cases same
  · refine ⟨⟨.initialized, .reserved false⟩, by simp [child, inRange], ?_⟩
    simp only [child, Sparse.Item.effective, inRange, ite_true, Option.getD_some]
    exact ReadEntry.inactiveReserved .initialized true false rfl

private theorem source_read : (state true).blocks.read [0] place = some (state true).blocks :=
  read_blocks rfl rfl stable

private theorem target_read : (state false).blocks.read [0] place = some (state false).blocks :=
  (read_transfer rfl rfl rfl tree_related stable entries source_read).2

private theorem run {c : Bool} (read : (state c).blocks.read [0] place = some (state c).blocks) :
    (state c).copy place = some (value c, state c) :=
  (Sparse.State.copy_positive_iff _ _ _ _ (by decide)).mpr ⟨rfl, (state c).blocks, read, rfl⟩

private theorem step {c : Bool} (read : (state c).blocks.read [0] place = some (state c).blocks) :
    Source.PrimStep Source.CopyBindHead (.copy (.place place)) (state c) (.val (value c)) (state c) [] :=
  (Source.prim_step_copy_iff Source.HeadBounds.copyBind _ _ _ _ _).mpr ⟨_, run read, rfl, rfl⟩

private theorem noPrivate : PublicRange maps (state true) place := by
  intro loc _
  simp [maps, Maps.empty, heapletProjection, HeapletView.privateAt, TagView.viewByte, Iris.Std.get?_empty]

private theorem state_related :
    StateRel PublicScalar.Observation (heapletProjection (state true).blocks.layout maps.tags maps.target)
      (callProjection (state true).blocks.layout maps.calls) (state false) (state true) := by
  refine ⟨?_, block_rel, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro loc
    by_cases first : loc = (1, 0) <;> simp [state, first]
  · intro loc _
    left
    intro byte lookup
    by_cases first : loc = (1, 0)
    · subst loc
      exact ⟨.poison, rfl, Or.inr rfl⟩
    · exact ⟨byte, by simpa [state, first] using lookup, Or.inl rfl⟩
  · simp [maps, Maps.empty, callProjection, Iris.Std.get?_empty]
  · intro c d p q tag loc _ first
    simp [maps, Maps.empty, callProjection, Iris.Std.get?_empty] at first

private theorem empty_calls (c : Bool) : CallResource.Interprets ∅ (state c) := by
  constructor <;> intros <;> simp_all [Iris.Std.get?_empty]

private theorem empty_views : TagView.Mixed.Interpretation maps.tags ∅ ∅ (state false) (state true) := by
  have projects (c : Bool) : TagView.Mixed.Projects maps.tags ∅ (state c) := by
    constructor <;> intros <;> simp_all [TagView.viewByte, Iris.Std.get?_empty]
  refine ⟨?_, projects false, projects true, fun _ _ => rfl⟩
  intro tag kind found
  by_cases same : tag = 1
  · subst tag
    decide
  · change get? (Iris.Std.insert (∅ : TagView.Table) 1 .publicTag) tag = some kind at found
    rw [Iris.Std.get?_insert_ne (Ne.symm same), Iris.Std.get?_empty] at found
    contradiction

variable {GF : BundledGFunctors} [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]
  [CallResource.Simulation.Program.Resource GF] [CallResource.Public.Resource GF] [Taint.Resource GF]
local bi (IProp GF)

omit [CallResource.Resource GF] [HeapView.Resource GF]
  [CallResource.Simulation.Program.Resource GF] [Taint.Resource GF] in
private theorem public_heap {names : Composite.Names} {t s : Sparse.State}
    {view : HeapletView} {owners : CallMap}
    (target : t.heap = (state false).heap) (source : s.heap = (state true).heap) :
    ⊢ PublicHeap.Related (GF := GF) names.borrow.tags names.publicCalls view owners t s := by
  iunfold PublicHeap.Related
  isplit
  · exact pure_intro (fun loc => by rw [target, source]; exact state_related.heapDomain loc)
  imodintro
  iintro %loc %present
  ileft
  iunfold PublicScalar.At
  imodintro
  iintro %byte %lookup
  rw [target] at lookup
  by_cases first : loc = (1, 0)
  · subst loc
    iexists .poison
    simp only [PublicScalar.Related, PublicScalar.withCalls]
    isplit
    · exact pure_intro (by rw [source]; rfl)
    · itrivial
  · have lookupS : s.heap loc = some byte := by rw [source]; simpa [state, first] using lookup
    have integer : ∃ n, byte = .integer n := by
      by_cases second : loc = (1, 1)
      · subst loc
        cases lookup
        exact ⟨12, rfl⟩
      · by_cases foreign : loc = (2, 0)
        · subst loc
          cases lookup
          exact ⟨37, rfl⟩
        · simp [state, first, second, foreign] at lookup
    obtain ⟨n, rfl⟩ := integer
    iexists .integer n
    simp only [PublicScalar.Related, PublicScalar.withCalls]
    iframe %lookupS

theorem copy_two_bytes :
    ⊢ |==> ∃ names : Composite.Names,
      WithPublicHeap (GF := GF) names ∅ ∅ PublicScalar.Observation maps (state false) (state true) ∗
      Results names.borrow.tags names.publicCalls (value false) (value true) ∗
      PublicScalar.At names.borrow.tags names.publicCalls (state false) (state true) (2, 0) ∗
      ⌜(state true).blocks 1 ≠ (state false).blocks 1 ∧
        Source.PrimStep Source.CopyBindHead (.copy (.place place)) (state false) (.val (value false))
          (state false) [] ∧
        Source.PrimStep Source.CopyBindHead (.copy (.place place)) (state true) (.val (value true))
          (state true) []⌝ := by
  have init := CallResource.Simulation.init_empty (GF := GF) PublicScalar.Observation
  simp only [World, CallResource.World, TagView.Mixed.Views] at init
  imod init with ⟨%borrow, _, ⟨_, callAuth⟩, ⟨_, tagAuth, targetAuth, sourceAuth⟩⟩
  imod (CallResource.Simulation.Program.init (GF := GF) ∅ ∅) with ⟨%programs, #tables⟩
  imod (CallResource.Public.init (GF := GF) borrow.calls (state false) (state true)) with ⟨%calls, registry⟩
  imod (Taint.init (GF := GF) (state true)) with ⟨%taint, taintAuth⟩
  imod (TagView.insert (tag := 1) (next := .publicTag) (by simp [Iris.Std.get?_empty]) iprop(True))
    $$ [$tagAuth] with ⟨tagAuth, #tag, _⟩
  let names : Composite.Names := ⟨programs, borrow, calls, taint⟩
  ihave #heap := public_heap (GF := GF) (names := names) (t := state false) (s := state true)
    (view := heapletProjection (state true).blocks.layout maps.tags maps.target)
    (owners := callProjection (state true).blocks.layout maps.calls) rfl rfl
  ihave #other := (PublicHeap.at_public (GF := GF) (t := state false) (s := state true)
    (tags := names.borrow.tags) (publicCalls := names.publicCalls)
    (view := heapletProjection (state true).blocks.layout maps.tags maps.target)
    (owners := callProjection (state true).blocks.layout maps.calls) (loc := (2, 0)) (by rfl) (by
    simp [maps, Maps.empty, heapletProjection, HeapletView.privateAt, TagView.viewByte, Iris.Std.get?_empty])) $$ heap
  have related := state_related
  have views := empty_views
  simp only [maps, Maps.empty] at related views
  isimp only [names, maps, Maps.empty] at heap
  ihave world : WithPublicHeap (GF := GF) names ∅ ∅ PublicScalar.Observation maps (state false) (state true)
      $$ [callAuth tagAuth targetAuth sourceAuth registry taintAuth]
  · simp only [names, WithPublicHeap, Interp, World, CallResource.World, TagView.Mixed.Views, maps, Maps.empty]
    iframe tables %related callAuth tagAuth targetAuth sourceAuth registry taintAuth heap %views
    exact pure_intro ⟨empty_calls false, empty_calls true⟩
  ihave #pointer : PublicScalar.Related names.borrow.tags names.publicCalls
      (.pointer place.location place.tag) (.pointer place.location place.tag) $$ []
  · isimp only [names, place, PublicScalar.Related, PublicScalar.withCalls]
    iframe tag
    exact pure_intro ⟨trivial, trivial⟩
  have matchStep := match_directional (GF := GF) names (maps := maps)
    (targetProgram := ∅) (sourceProgram := ∅) (scalar := PublicScalar.Observation)
    Source.HeadBounds.copyBind Source.HeadBounds.copyBind rfl (by decide) rfl rfl stable
    entries noPrivate ⟨_, _, _, step source_read⟩ (step target_read)
    iprop(PublicScalar.At names.borrow.tags names.publicCalls (state false) (state true) (2, 0))
  ihave ⟨%vt, %vs, %back, %matched, world, results, #framed⟩ := matchStep $$ [$world $pointer $other]
  rcases matched with ⟨out, _, _, rfl, source⟩
  cases out
  obtain ⟨actual, copy, result, _⟩ := (Source.prim_step_copy_iff Source.HeadBounds.copyBind _ _ _ _ _).mp source
  have same : actual = value true := congrArg Prod.fst (Option.some.inj (copy.symm.trans (run source_read)))
  subst actual
  cases result
  imodintro
  iexists names
  iframe world results framed
  exact pure_intro ⟨trees_differ, step target_read, source⟩

private theorem freeze_covered {off : Int} (inside : off ∈ freezePlace.offsets) : off = 0 ∨ off = 1 := by
  simpa [freezePlace, Sparse.Place.offsets, List.range_succ] using inside

private theorem freeze_related :
    ProtectedWrite.SparseTreeEqual [0] .forwards (freezeTree .frozen) (freezeTree .active) := by
  intro off
  refine ⟨rfl, ?_⟩
  intro a am b bm tag
  simp only [freezeTree, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at am bm
  rcases am with rfl | rfl <;> rcases bm with rfl | rfl
  · exact ⟨rfl, .refl _⟩
  · cases tag
  · cases tag
  · refine ⟨rfl, ?_⟩
    by_cases inRange : off = 0 ∨ off = 1
    · simp only [Sparse.Item.project, Sparse.Item.effective, freezeChild, inRange, ite_true, Option.getD_some]
      exact .directional .initialized (.active rfl)
    · simp [Sparse.Item.project, Sparse.Item.effective, freezeChild, inRange]
      exact .refl _

private theorem freeze_state_related :
    StateRel PublicScalar.Observation
      (heapletProjection (freezeState true .frozen).blocks.layout freezeMaps.tags freezeMaps.target)
      (callProjection (freezeState true .frozen).blocks.layout freezeMaps.calls)
      (freezeState false .active) (freezeState true .frozen) := by
  refine ⟨state_related.heapDomain, ?_, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro block
    by_cases first : block = 1
    · subst block
      exact freeze_related
    · change ProtectorEnd.BlockEqual [0] _ _
      simpa only [freezeState, replaceBlock, first, ite_false] using block_rel block
  · intro loc present
    rcases state_related.heap loc present with publicByte | privateAt
    · exact Or.inl publicByte
    · have noViews : ¬ (heapletProjection (state true).blocks.layout maps.tags maps.target).privateAt
          (callProjection (state true).blocks.layout maps.calls) loc := by
        simp [maps, Maps.empty, heapletProjection, HeapletView.privateAt, TagView.viewByte, Iris.Std.get?_empty]
      exact (noViews privateAt).elim
  · simp [freezeMaps, Maps.empty, callProjection, Iris.Std.get?_empty]
  · intro c d p q tag loc _ first
    simp [freezeMaps, Maps.empty, callProjection, Iris.Std.get?_empty] at first

private theorem freeze_stable : Materialized freezePlace [0] (freezeTree .frozen) := by
  intro item member off inside
  have inRange := freeze_covered inside
  simp only [freezeTree, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact ⟨⟨.initialized, .active⟩, by simp [root, inRange],
      by simp [root, Sparse.Item.readAt, Sparse.Item.effective, inRange]; rfl⟩
  · exact ⟨⟨.initialized, .frozen⟩, by simp [freezeChild, inRange],
      by simp [freezeChild, Sparse.Item.readAt, Sparse.Item.effective, inRange]; rfl⟩

private theorem freeze_entries : UpdatingEntries freezePlace [0] (freezeTree .frozen) (freezeTree .active) := by
  intro a am b bm same off inside
  have inRange := freeze_covered inside
  simp only [freezeTree, List.mem_cons, List.not_mem_nil, or_false] at am bm
  rcases am with rfl | rfl <;> rcases bm with rfl | rfl
  · exact ⟨⟨.initialized, .active⟩, by simp [root, inRange],
      by simpa [root, Sparse.Item.effective, inRange] using UpdatingEntry.stable (ReadEntry.same _)⟩
  · cases same
  · cases same
  · refine ⟨⟨.initialized, .active⟩, by simp [freezeChild, inRange], ?_⟩
    simp only [freezeChild, Sparse.Item.effective, inRange, ite_true, Option.getD_some]
    exact .freeze rfl rfl

private theorem frozen_source_read :
    (freezeState true .frozen).blocks.read [0] freezePlace = some (freezeState true .frozen).blocks :=
  read_blocks rfl rfl freeze_stable

private theorem frozen_target_read :
    (freezeState false .active).blocks.read [0] freezePlace = some (freezeState false .frozen).blocks := by
  have rootRead : root.read [0] [0] [0, 1] = some root := by
    simp only [Sparse.Item.read]
    split
    · congr 2
      funext off
      by_cases inside : off ∈ ([0, 1] : List Int)
      · have inRange : off = 0 ∨ off = 1 := by simpa using inside
        simp [inside, root, Sparse.Item.readAt, Sparse.Item.effective, inRange]; rfl
      · simp [inside, root]
    · contradiction
  have childRead : (freezeChild .active).read [0] [0] [0, 1] = some (freezeChild .frozen) := by
    simp only [Sparse.Item.read]
    split
    · congr 2
      funext off
      by_cases inside : off ∈ ([0, 1] : List Int)
      · have inRange : off = 0 ∨ off = 1 := by simpa using inside
        simp [inside, freezeChild, Sparse.Item.readAt, Sparse.Item.effective, inRange]; rfl
      · have outside : ¬(off = 0 ∨ off = 1) := by simpa using inside
        simp [inside, freezeChild, outside]
    · contradiction
  have found : (freezeState false .active).blocks 1 = some (freezeTree .active) := rfl
  have mapped : (freezeTree .active).mapM (fun item => item.read [0] [0] [0, 1]) =
      some (freezeTree .frozen) := by
    simp [freezeTree, List.mapM_cons, rootRead, childRead]
  unfold Sparse.Blocks.read
  change ((freezeState false .active).blocks 1 >>= _) = _
  rw [found]
  have hasTag : ((freezeTree .active).map Sparse.Item.info).any (fun info => info.tag == freezePlace.tag) = true := rfl
  simp only [bind, Option.bind_some, hasTag, ite_true]
  change (((freezeTree .active).mapM (fun item => item.read [0] [0] [0, 1])) >>= _) = _
  rw [mapped]
  simp only [bind, Option.bind_some, Option.pure_def, Option.some.injEq]
  funext b
  by_cases selected : b = 1 <;> simp [freezeState, freezePlace, replaceBlock, selected]

private theorem freezing_step {side : Bool} {before after : Permission}
    (read : (freezeState side before).blocks.read [0] freezePlace = some (freezeState side after).blocks) :
    Source.PrimStep Source.CopyBindHead (.copy (.place freezePlace)) (freezeState side before)
      (.val (value side)) (freezeState side after) [] := by
  apply (Source.prim_step_copy_iff Source.HeadBounds.copyBind _ _ _ _ _).mpr
  refine ⟨_, (Sparse.State.copy_positive_iff _ _ _ _ (by decide)).mpr ?_, rfl, rfl⟩
  exact ⟨rfl, _, read, rfl⟩

private theorem frozen_changed :
    (freezeState false .frozen).blocks 1 ≠ (freezeState false .active).blocks 1 := by
  intro eq
  have entries := congrArg (fun blocks : Option Sparse.Tree =>
    blocks.bind (fun items => items[1]?.bind (fun i => i.entries 0))) eq
  cases (show some (⟨.initialized, .frozen⟩ : LazyPermission) = some ⟨.initialized, .active⟩ from entries)

private theorem freezing_frame : ReadFrame freezeMaps 1 := by
  constructor
  · simp [freezeMaps, Maps.empty, TagView.viewByte, Iris.Std.get?_empty]
  · intros
    simp_all [freezeMaps, Maps.empty, Iris.Std.get?_empty]

private theorem freeze_public : PublicRange freezeMaps (freezeState true .frozen) freezePlace := by
  intro loc _
  simp [freezeMaps, Maps.empty, heapletProjection, HeapletView.privateAt, TagView.viewByte, Iris.Std.get?_empty]

private theorem freeze_calls :
    CallResource.Interprets ∅ (freezeState false .active) ∧
      CallResource.Interprets ∅ (freezeState true .frozen) := by
  constructor <;> constructor <;> intros <;> simp_all [Iris.Std.get?_empty]

private theorem freeze_views :
    TagView.Mixed.Interpretation freezeMaps.tags ∅ ∅ (freezeState false .active) (freezeState true .frozen) := by
  have projects (c : Bool) (perm : Permission) : TagView.Mixed.Projects freezeMaps.tags ∅ (freezeState c perm) := by
    constructor <;> intros <;> simp_all [TagView.viewByte, Iris.Std.get?_empty]
  refine ⟨?_, projects false .active, projects true .frozen, fun _ _ => rfl⟩
  intro tag kind found
  by_cases same : tag = 0
  · subst tag
    decide
  · change get? (Iris.Std.insert (∅ : TagView.Table) 0 .publicTag) tag = some kind at found
    rw [Iris.Std.get?_insert_ne (Ne.symm same), Iris.Std.get?_empty] at found
    contradiction

theorem copy_freezes_child :
    ⊢ |==> ∃ names : Composite.Names,
      WithPublicHeap (GF := GF) names ∅ ∅ PublicScalar.Observation freezeMaps
        (freezeState false .frozen) (freezeState true .frozen) ∗
      Results names.borrow.tags names.publicCalls (value false) (value true) ∗
      PublicScalar.At names.borrow.tags names.publicCalls (freezeState false .frozen)
        (freezeState true .frozen) (2, 0) ∗
      ⌜(freezeState false .frozen).blocks 1 ≠ (freezeState false .active).blocks 1 ∧
        Source.PrimStep Source.CopyBindHead (.copy (.place freezePlace))
          (freezeState false .active) (.val (value false)) (freezeState false .frozen) [] ∧
        Source.PrimStep Source.CopyBindHead (.copy (.place freezePlace))
          (freezeState true .frozen) (.val (value true)) (freezeState true .frozen) []⌝ := by
  have init := CallResource.Simulation.init_empty (GF := GF) PublicScalar.Observation
  simp only [World, CallResource.World, TagView.Mixed.Views] at init
  imod init with ⟨%borrow, _, ⟨_, callAuth⟩, ⟨_, tagAuth, targetAuth, sourceAuth⟩⟩
  imod (CallResource.Simulation.Program.init (GF := GF) ∅ ∅) with ⟨%programs, #tables⟩
  imod (CallResource.Public.init (GF := GF) borrow.calls (freezeState false .active)
    (freezeState true .frozen)) with ⟨%calls, registry⟩
  imod (Taint.init (GF := GF) (freezeState true .frozen)) with ⟨%taint, taintAuth⟩
  imod (TagView.insert (tag := 0) (next := .publicTag) (by simp [Iris.Std.get?_empty]) iprop(True))
    $$ [$tagAuth] with ⟨tagAuth, #tag, _⟩
  let names : Composite.Names := ⟨programs, borrow, calls, taint⟩
  let target := freezeState false .active
  let source := freezeState true .frozen
  let view := heapletProjection source.blocks.layout freezeMaps.tags freezeMaps.target
  let owners := callProjection source.blocks.layout freezeMaps.calls
  ihave #heap := public_heap (GF := GF) (names := names) (t := target) (s := source)
    (view := view) (owners := owners) rfl rfl
  ihave #other := (PublicHeap.at_public (GF := GF) (t := target) (s := source)
    (tags := names.borrow.tags) (publicCalls := names.publicCalls)
    (view := view) (owners := owners) (loc := (2, 0)) (by rfl) (by
      simp [view, freezeMaps, Maps.empty, heapletProjection, HeapletView.privateAt,
        TagView.viewByte, Iris.Std.get?_empty])) $$ heap
  have related := freeze_state_related
  have views := freeze_views
  have heldCalls := freeze_calls
  simp only [freezeMaps, Maps.empty] at related views
  isimp only [names, view, owners, freezeMaps, Maps.empty] at heap
  ihave world : WithPublicHeap (GF := GF) names ∅ ∅ PublicScalar.Observation freezeMaps target source
      $$ [callAuth tagAuth targetAuth sourceAuth registry taintAuth]
  · simp only [names, target, source, WithPublicHeap, Interp, World, CallResource.World,
      TagView.Mixed.Views, freezeMaps, Maps.empty]
    iframe tables %related %heldCalls callAuth tagAuth targetAuth sourceAuth registry taintAuth heap %views
  ihave #pointer : PublicScalar.Related names.borrow.tags names.publicCalls
      (.pointer freezePlace.location freezePlace.tag) (.pointer freezePlace.location freezePlace.tag) $$ []
  · isimp only [names, freezePlace, PublicScalar.Related, PublicScalar.withCalls]
    iframe tag
    exact pure_intro ⟨trivial, trivial⟩
  have keep : PublicScalar.At (GF := GF) names.borrow.tags names.publicCalls target source (2, 0) ⊢
      PublicScalar.At (GF := GF) names.borrow.tags names.publicCalls
        (freezeState false .frozen) source (2, 0) := by
    simp only [PublicScalar.At, target, freezeState]
    exact .rfl
  ihave #other := keep $$ other
  have matchStep := match_freezing (GF := GF) names (maps := freezeMaps)
    (targetProgram := ∅) (sourceProgram := ∅) (scalar := PublicScalar.Observation)
    Source.HeadBounds.copyBind Source.HeadBounds.copyBind rfl (by decide) rfl rfl freeze_stable
    freeze_entries freeze_public freezing_frame ⟨_, _, _, freezing_step frozen_source_read⟩
    (freezing_step frozen_target_read)
    iprop(PublicScalar.At names.borrow.tags names.publicCalls (freezeState false .frozen) source (2, 0))
  isimp only [target, source] at world other
  ihave ⟨%vt, %vs, %back, %matched, world, results, #framed⟩ := matchStep $$ [$world $pointer $other]
  rcases matched with ⟨out, _, rfl, sourceStep⟩
  cases out
  obtain ⟨actual, copy, result, _⟩ := (Source.prim_step_copy_iff Source.HeadBounds.copyBind _ _ _ _ _).mp sourceStep
  have physical : (freezeState true .frozen).copy freezePlace = some (value true, freezeState true .frozen) :=
    (Sparse.State.copy_positive_iff _ _ _ _ (by decide)).mpr ⟨rfl, _, frozen_source_read, rfl⟩
  have same : actual = value true := congrArg Prod.fst (Option.some.inj (copy.symm.trans physical))
  subst actual
  cases result
  imodintro
  iexists names
  iframe world results framed
  exact pure_intro ⟨frozen_changed, freezing_step frozen_target_read, sourceStep⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Example
