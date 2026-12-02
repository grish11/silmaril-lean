module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Example.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Public.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicHeap.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicScalar.Thms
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
open Iris Iris.Algebra Iris.BI Iris.Std.PartialMap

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

private theorem freeze_view_key {key : Sparse.NumericTag × Block} {bytes : HeapView.Contents}
    (found : get? freezeView key = some bytes) : key = (1, 1) ∧ bytes = freezeBytes := by
  by_cases same : key = (1, 1)
  · subst key
    exact ⟨rfl, Option.some.inj found |>.symm⟩
  · rw [freezeView, Iris.Std.get?_insert_ne (Ne.symm same), Iris.Std.get?_empty] at found
    contradiction

private theorem freeze_view_byte {tag : Sparse.NumericTag} {loc : Location} {value : Sparse.Scalar}
    (found : TagView.viewByte freezeView tag loc = some value) :
    tag = 1 ∧ ((loc = (1, 1) ∧ value = .integer 12) ∨ (loc = (1, 2) ∧ value = .integer 25)) := by
  unfold TagView.viewByte at found
  cases atKey : get? freezeView (tag, loc.1) with
  | none => simp [atKey] at found
  | some bytes =>
    obtain ⟨key, rfl⟩ := freeze_view_key atKey
    have tagEq : tag = 1 := congrArg Prod.fst key
    have blockEq := congrArg Prod.snd key
    cases loc with
    | mk block off =>
      change block = 1 at blockEq
      subst block tag
      have atOff : get? freezeBytes off = some value := by simpa [atKey] using found
      refine ⟨rfl, ?_⟩
      by_cases one : off = 1
      · subst off
        exact Or.inl ⟨rfl, (Option.some.inj atOff).symm⟩
      · rw [freezeBytes, Iris.Std.get?_insert_ne (Ne.symm one)] at atOff
        by_cases two : off = 2
        · subst off
          exact Or.inr ⟨rfl, (Option.some.inj atOff).symm⟩
        · rw [TagView.Mixed.byteAt, Iris.Std.get?_insert_ne (Ne.symm two),
            Iris.Std.get?_empty] at atOff
          contradiction

private theorem freeze_no_private (loc : Location) :
    ¬ (heapletProjection (freezeState true .frozen).blocks.layout freezeMaps.tags freezeMaps.target).privateAt
      (callProjection (freezeState true .frozen).blocks.layout freezeMaps.calls) loc := by
  intro held
  rcases held with ⟨tag, kind, present⟩ | ⟨c, tag, payload, _, owner, _⟩
  · cases found : TagView.viewByte freezeView tag loc with
    | none => simp [freezeMaps, found] at present
    | some value =>
      have tagEq := (freeze_view_byte found).1
      subst tag
      cases (show some TagView.Kind.publicTag = some .localTag from kind)
  · simp [freezeMaps, Maps.empty, callProjection, Iris.Std.get?_empty] at owner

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
    by_cases zero : off = 0
    · simp only [Sparse.Item.project, Sparse.Item.effective, freezeChild, zero, ite_true, Option.getD_some]
      exact .directional .initialized (.active rfl)
    · by_cases extra : off = 1 ∨ off = 2 <;>
        simp [Sparse.Item.project, Sparse.Item.effective, freezeChild, zero, extra] <;>
        exact .refl _

private theorem freeze_state_related :
    StateRel PublicScalar.Observation
      (heapletProjection (freezeState true .frozen).blocks.layout freezeMaps.tags freezeMaps.target)
      (callProjection (freezeState true .frozen).blocks.layout freezeMaps.calls)
      (freezeState false .active) (freezeState true .frozen) := by
  refine ⟨?_, ?_, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro loc
    by_cases extra : loc = (1, 2)
    · simp [freezeState, extra]
    · simpa [freezeState, extra] using state_related.heapDomain loc
  · intro block
    by_cases first : block = 1
    · subst block
      exact freeze_related
    · change ProtectorEnd.BlockEqual [0] _ _
      simpa only [freezeState, replaceBlock, first, ite_false] using block_rel block
  · intro loc present
    left
    by_cases extra : loc = (1, 2)
    · subst loc
      intro byte lookup
      cases lookup
      exact ⟨.integer 25, rfl, Or.inl rfl⟩
    · have presentOld : ((state false).heap loc).isSome = true := by
        simpa [freezeState, extra] using present
      rcases state_related.heap loc presentOld with publicByte | privateAt
      · simpa only [PublicAt, freezeState, extra, ite_false] using publicByte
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
  have notExtra : off ≠ 2 := by omega
  simp only [freezeTree, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact ⟨⟨.initialized, .active⟩, by simp [freezeRoot, root, inRange, notExtra],
      by simp [freezeRoot, root, Sparse.Item.readAt, Sparse.Item.effective, inRange, notExtra]; rfl⟩
  · rcases inRange with rfl | rfl <;> exact ⟨⟨.initialized, .frozen⟩, rfl, rfl⟩

private theorem freeze_entries : UpdatingEntries freezePlace [0] (freezeTree .frozen) (freezeTree .active) := by
  intro a am b bm same off inside
  have inRange := freeze_covered inside
  have notExtra : off ≠ 2 := by omega
  simp only [freezeTree, List.mem_cons, List.not_mem_nil, or_false] at am bm
  rcases am with rfl | rfl <;> rcases bm with rfl | rfl
  · exact ⟨⟨.initialized, .active⟩, by simp [freezeRoot, root, inRange, notExtra],
      by simpa [freezeRoot, root, Sparse.Item.effective, inRange, notExtra] using UpdatingEntry.stable (ReadEntry.same _)⟩
  · cases same
  · cases same
  · rcases inRange with rfl | rfl
    · exact ⟨⟨.initialized, .active⟩, rfl, .freeze rfl rfl⟩
    · exact ⟨⟨.initialized, .frozen⟩, rfl, .stable (.same _)⟩

private theorem frozen_source_read :
    (freezeState true .frozen).blocks.read [0] freezePlace = some (freezeState true .frozen).blocks :=
  read_blocks rfl rfl freeze_stable

private theorem frozen_target_read :
    (freezeState false .active).blocks.read [0] freezePlace = some (freezeState false .frozen).blocks := by
  have rootRead : freezeRoot.read [0] [0] [0, 1] = some freezeRoot := by
    simp only [Sparse.Item.read]
    split
    · congr 2
      funext off
      by_cases inside : off ∈ ([0, 1] : List Int)
      · have inRange : off = 0 ∨ off = 1 := by simpa using inside
        have notExtra : off ≠ 2 := by omega
        simp [inside, freezeRoot, root, Sparse.Item.readAt, Sparse.Item.effective, inRange, notExtra]; rfl
      · simp [inside, freezeRoot, root]
    · contradiction
  have childRead : (freezeChild .active).read [0] [0] [0, 1] = some (freezeChild .frozen) := by
    simp only [Sparse.Item.read]
    split
    · congr 2
      funext off
      by_cases inside : off ∈ ([0, 1] : List Int)
      · have inRange : off = 0 ∨ off = 1 := by simpa using inside
        rcases inRange with rfl | rfl <;> rfl
      · have outside : off ≠ 0 := by
          intro zero
          subst off
          exact inside (by simp)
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

private theorem freezing_control : ReadPublicControl freezeMaps (freezeState false .active) freezePlace := by
  constructor
  intro tag loc value kind tagAt byteAt inside
  obtain ⟨rfl, same | outside⟩ := freeze_view_byte byteAt
  · obtain ⟨rfl, rfl⟩ := same
    refine ⟨(Option.some.inj tagAt).symm, ?_⟩
    intro tree found item member
    cases Option.some.inj (show some (freezeTree .active) = some tree from found)
    simp only [freezeTree, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> intro _ <;> rfl
  · obtain ⟨rfl, _⟩ := outside
    exact (show ((1, 2) : Location) ∉ freezePlace.locations by decide) inside |>.elim

private theorem freeze_public : PublicRange freezeMaps (freezeState true .frozen) freezePlace :=
  fun loc _ => freeze_no_private loc

private theorem freeze_calls :
    CallResource.Interprets ∅ (freezeState false .active) ∧
      CallResource.Interprets ∅ (freezeState true .frozen) := by
  constructor <;> constructor <;> intros <;> simp_all [Iris.Std.get?_empty]

private theorem freeze_control (c : Bool) (perm : Permission) {loc : Location} {value : Sparse.Scalar}
    (covered : (loc = (1, 1) ∧ value = .integer 12) ∨ (loc = (1, 2) ∧ value = .integer 25)) :
    TagView.PublicControl (freezeState c perm) loc 1 value := by
  have block : loc.1 = 1 := by rcases covered with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  have byte : (freezeState c perm).heap loc = some value := by
    rcases covered with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have childFrozen : (freezeChild perm).effective loc.2 = ⟨.initialized, .frozen⟩ := by
    rcases covered with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  have rootActive : freezeRoot.effective loc.2 = ⟨.initialized, .active⟩ := by
    rcases covered with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  intro tree found item mem tag _
  rw [block] at found
  have eq : freezeTree perm = tree := Option.some.inj found
  subst tree
  simp only [freezeTree, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · cases (show 0 = 1 from tag)
  · refine ⟨⟨childFrozen, ?_⟩, byte⟩
    intro other member
    simp only [freezeTree, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · change (freezeRoot.effective loc.2).permission ≠ Permission.disabled
      rw [rootActive]
      intro impossible
      cases impossible
    · exact True.intro

private theorem freeze_views :
    TagView.Mixed.Interpretation freezeMaps.tags freezeView freezeView
      (freezeState false .active) (freezeState true .frozen) := by
  have projects (c : Bool) (perm : Permission) :
      TagView.Mixed.Projects freezeMaps.tags freezeView (freezeState c perm) := by
    constructor
    · intro tag block bytes found
      have tagEq := congrArg Prod.fst (freeze_view_key found).1
      change tag = 1 at tagEq
      subst tag
      exact ⟨.publicTag, rfl, by intro impossible; cases impossible⟩
    · intro tag first second xs ys old new
      exact (congrArg Prod.snd (freeze_view_key old).1).trans
        (congrArg Prod.snd (freeze_view_key new).1).symm
    · intro tag loc value kind tagAt byteAt
      obtain ⟨rfl, covered⟩ := freeze_view_byte byteAt
      have kindEq : .publicTag = kind := Option.some.inj tagAt
      subst kind
      exact freeze_control c perm covered
  refine ⟨?_, projects false .active, projects true .frozen, fun _ _ => rfl⟩
  intro tag kind found
  by_cases one : tag = 1
  · subst tag
    decide
  · by_cases zero : tag = 0
    · subst tag
      decide
    · change get? freezeTags tag = some kind at found
      rw [freezeTags, Iris.Std.get?_insert_ne (Ne.symm one),
        Iris.Std.get?_insert_ne (Ne.symm zero), Iris.Std.get?_empty] at found
      contradiction

omit [CallResource.Resource GF] [HeapView.Resource GF]
  [CallResource.Simulation.Program.Resource GF] [Taint.Resource GF] in
private theorem freeze_heap {names : Composite.Names} :
    ⊢ PublicHeap.Related (GF := GF) names.borrow.tags names.publicCalls
      (heapletProjection (freezeState true .frozen).blocks.layout freezeMaps.tags freezeMaps.target)
      (callProjection (freezeState true .frozen).blocks.layout freezeMaps.calls)
        (freezeState false .active) (freezeState true .frozen) := by
  let view : HeapletView := heapletProjection (state true).blocks.layout maps.tags maps.target
  let owners : CallMap := callProjection (state true).blocks.layout maps.calls
  ihave #heap := public_heap (GF := GF) (names := names) (t := state false) (s := state true)
    (view := view) (owners := owners) rfl rfl
  have restore := PublicHeap.update (GF := GF) (tags := names.borrow.tags)
    (publicCalls := names.publicCalls) (view := view) (owners := owners)
    (t := state false) (s := state true) (t' := freezeState false .active) (s' := freezeState true .frozen)
    (view' := heapletProjection (freezeState true .frozen).blocks.layout freezeMaps.tags freezeMaps.target)
    (owners' := callProjection (freezeState true .frozen).blocks.layout freezeMaps.calls)
    (fun loc => loc = (1, 2)) freeze_state_related.heapDomain
    (fun loc away => by simp [freezeState, away]) (fun loc away => by simp [freezeState, away])
    (by
      intro loc _ old
      simp [view, maps, Maps.empty, heapletProjection, HeapletView.privateAt,
        TagView.viewByte, Iris.Std.get?_empty] at old)
  iapply restore $$ heap
  imodintro
  iintro %loc %hit
  obtain ⟨rfl, _⟩ := hit
  ileft
  iapply (PublicScalar.at_of_lookup (target := .integer 25) (source := .integer 25) rfl rfl)
  simp only [PublicScalar.Related, PublicScalar.withCalls]
  exact pure_intro trivial

theorem copy_freezes_child :
    ⊢ |==> ∃ names : Composite.Names,
      WithPublicHeap (GF := GF) names ∅ ∅ PublicScalar.Observation freezeMaps
        (freezeState false .frozen) (freezeState true .frozen) ∗
      Results names.borrow.tags names.publicCalls (value false) (value true) ∗
      ghost_map_elem names.borrow.target .discard (1, 1) freezeBytes ∗
      PublicScalar.At names.borrow.tags names.publicCalls (freezeState false .frozen)
        (freezeState true .frozen) (2, 0) ∗
      ⌜(freezeState false .frozen).blocks 1 ≠ (freezeState false .active).blocks 1 ∧
        Source.PrimStep Source.CopyBindHead (.copy (.place freezePlace))
          (freezeState false .active) (.val (value false)) (freezeState false .frozen) [] ∧
        Source.PrimStep Source.CopyBindHead (.copy (.place freezePlace))
          (freezeState true .frozen) (.val (value true)) (freezeState true .frozen) [] ∧
        TagView.PublicControl (freezeState false .frozen) (1, 1) 1 (.integer 12) ∧
        TagView.PublicControl (freezeState false .frozen) (1, 2) 1 (.integer 25)⌝ := by
  have init := CallResource.Simulation.init_empty (GF := GF) PublicScalar.Observation
  simp only [World, CallResource.World, TagView.Mixed.Views] at init
  imod init with ⟨%borrow, _, ⟨_, callAuth⟩, ⟨_, tagAuth, targetAuth, sourceAuth⟩⟩
  imod (CallResource.Simulation.Program.init (GF := GF) ∅ ∅) with ⟨%programs, #tables⟩
  imod (CallResource.Public.init (GF := GF) borrow.calls (freezeState false .active)
    (freezeState true .frozen)) with ⟨%calls, registry⟩
  imod (Taint.init (GF := GF) (freezeState true .frozen)) with ⟨%taint, taintAuth⟩
  imod (TagView.insert (tag := 0) (next := .publicTag) (by simp [Iris.Std.get?_empty]) iprop(True))
    $$ [$tagAuth] with ⟨tagAuth, #tag, _⟩
  imod (TagView.insert (tag := 1) (next := .publicTag) (by
    rw [Iris.Std.get?_insert_ne (by decide), Iris.Std.get?_empty]) iprop(True))
    $$ [$tagAuth] with ⟨tagAuth, #childTag, _⟩
  imod ghost_map_insert_persist (m := (∅ : HeapView.Map)) (1, 1) freezeBytes rfl
    $$ targetAuth with ⟨targetAuth, #targetView⟩
  imod ghost_map_insert_persist (m := (∅ : HeapView.Map)) (1, 1) freezeBytes rfl
    $$ sourceAuth with ⟨sourceAuth, #sourceView⟩
  let names : Composite.Names := ⟨programs, borrow, calls, taint⟩
  let target := freezeState false .active
  let source := freezeState true .frozen
  let view := heapletProjection source.blocks.layout freezeMaps.tags freezeMaps.target
  let owners := callProjection source.blocks.layout freezeMaps.calls
  ihave #heap := freeze_heap (GF := GF) (names := names)
  ihave #other := (PublicHeap.at_public (GF := GF) (t := target) (s := source)
    (tags := names.borrow.tags) (publicCalls := names.publicCalls)
    (view := view) (owners := owners) (loc := (2, 0)) (by rfl) (freeze_no_private (2, 0))) $$ heap
  have related := freeze_state_related
  have views := freeze_views
  have heldCalls := freeze_calls
  simp only [freezeMaps, Maps.empty, freezeView, freezeTags] at related views
  isimp only [names, target, source, view, owners, freezeMaps, Maps.empty, freezeView, freezeTags] at heap
  ihave world : WithPublicHeap (GF := GF) names ∅ ∅ PublicScalar.Observation freezeMaps target source
      $$ [callAuth tagAuth targetAuth sourceAuth registry taintAuth]
  · simp only [names, target, source, WithPublicHeap, Interp, World, CallResource.World,
      TagView.Mixed.Views, freezeMaps, Maps.empty, freezeView, freezeTags]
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
  have matchStep := match_freezing_control (GF := GF) names (maps := freezeMaps)
    (targetProgram := ∅) (sourceProgram := ∅) (scalar := PublicScalar.Observation)
    Source.HeadBounds.copyBind Source.HeadBounds.copyBind rfl (by decide) rfl rfl freeze_stable
    freeze_entries freeze_public freezing_control ⟨_, _, _, freezing_step frozen_source_read⟩
    (freezing_step frozen_target_read)
    iprop(ghost_map_elem names.borrow.target .discard (1, 1) freezeBytes ∗
      PublicScalar.At names.borrow.tags names.publicCalls (freezeState false .frozen) source (2, 0))
  isimp only [target, source] at world other
  ihave ⟨%vt, %vs, %back, %matched, world, results, #viewFragment, #framed⟩ :=
    matchStep $$ [$world $pointer $targetView $other]
  rcases matched with ⟨out, _, rfl, sourceStep⟩
  cases out
  obtain ⟨actual, copy, result, _⟩ := (Source.prim_step_copy_iff Source.HeadBounds.copyBind _ _ _ _ _).mp sourceStep
  have physical : (freezeState true .frozen).copy freezePlace = some (value true, freezeState true .frozen) :=
    (Sparse.State.copy_positive_iff _ _ _ _ (by decide)).mpr ⟨rfl, _, frozen_source_read, rfl⟩
  have same : actual = value true := congrArg Prod.fst (Option.some.inj (copy.symm.trans physical))
  subst actual
  cases result
  isimp only [WithPublicHeap, Interp, World, TagView.Mixed.Views] at world
  icases world with ⟨⟨#programs, ⟨%st, callWorld, ⟨%viewInterp, tagWorld, mt, ms⟩⟩, publicCalls, taint⟩, #heap⟩
  have insideControl : TagView.PublicControl (freezeState false .frozen) (1, 1) 1 (.integer 12) :=
    viewInterp.target.control (kind := .publicTag) rfl rfl
  have outsideControl : TagView.PublicControl (freezeState false .frozen) (1, 2) 1 (.integer 25) :=
    viewInterp.target.control (kind := .publicTag) rfl rfl
  imodintro
  iexists names
  simp only [WithPublicHeap, Interp, World, TagView.Mixed.Views]
  iframe programs %st callWorld %viewInterp tagWorld mt ms publicCalls taint heap results viewFragment framed
  exact pure_intro ⟨frozen_changed, freezing_step frozen_target_read, sourceStep, insideControl, outsideControl⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Example
