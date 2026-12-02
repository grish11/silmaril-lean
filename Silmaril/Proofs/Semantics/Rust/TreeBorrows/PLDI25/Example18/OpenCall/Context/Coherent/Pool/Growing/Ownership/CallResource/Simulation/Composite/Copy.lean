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

private theorem read_entry {rel : Relation} {liveProt : Bool} {a b : LazyPermission}
    (related : ReadEntry rel liveProt a b)
    (source : applyAccessPerm .read rel liveProt a = some a) :
    applyAccessPerm .read rel liveProt b = some b := by
  cases related with
  | same => exact source
  | inactiveReserved init a b dead =>
    subst liveProt
    cases h : rel.isLocal <;> cases init <;> cases b <;>
      simp_all [applyAccessPerm, applyAccessPermInner, afterAccessInit]
  | localDirectional init localRead related =>
    cases related with
    | active dead =>
      cases init <;> simp_all [applyAccessPerm, applyAccessPermInner, afterAccessInit]
    | conflicted live =>
      cases init <;> simp_all [applyAccessPerm, applyAccessPermInner, afterAccessInit]

private abbrev infoKey (info : Sparse.ItemInfo) : Tag × Option Protector :=
  (info.path, info.protector)

private theorem metadata {calls : List CallId} {source target : Sparse.Tree}
    (related : ProtectedWrite.SparseTreeEqual calls .forwards source target) :
    (source.map Sparse.Item.info).map infoKey = (target.map Sparse.Item.info).map infoKey := by
  simpa [infoKey, List.map_map, Function.comp_def, Sparse.Item.project] using (related 0).metadata

private theorem path_tag (info : Sparse.ItemInfo) : info.path.getLastD 0 = info.tag := by
  simp [Sparse.ItemInfo.path]

private theorem tag_queries (tag : Sparse.NumericTag) (items : List Sparse.ItemInfo) :
    (items.any (fun info => info.tag == tag) =
      (items.map infoKey).any (fun key => key.1.getLastD 0 == tag)) ∧
    (Sparse.tagPath items tag =
      ((List.find? (fun key : Tag × Option Protector => key.1.getLastD 0 == tag)
        (items.map infoKey)).map Prod.fst).getD [tag]) := by
  induction items with
  | nil => exact ⟨rfl, rfl⟩
  | cons item rest ih =>
    constructor
    · simp only [List.map_cons, List.any_cons, infoKey, path_tag, ← ih.1]
    · simp only [Sparse.tagPath, List.find?_cons, List.map_cons, infoKey, path_tag]
      cases h : item.tag == tag
      · exact ih.2
      · rfl

private theorem target_item {source target : Sparse.Tree} {b : Sparse.Item}
    (eq : (source.map Sparse.Item.info).map infoKey = (target.map Sparse.Item.info).map infoKey)
    (mem : b ∈ target) :
    ∃ a ∈ source, a.info.path = b.info.path ∧ a.info.protector = b.info.protector := by
  have key : infoKey b.info ∈ (source.map Sparse.Item.info).map infoKey := by
    rw [eq]
    exact List.mem_map_of_mem (List.mem_map_of_mem mem)
  simp only [List.map_map, List.mem_map, Function.comp_apply] at key
  obtain ⟨a, member, same⟩ := key
  exact ⟨a, member, congrArg Prod.fst same, congrArg Prod.snd same⟩

/-- Stable read access transfers from the source tree to the related target
tree, preserving the target map exactly. -/
theorem read_transfer {p : Sparse.Place} {sc tc : List CallId} {sb tb sb' : Sparse.Blocks}
    {st tt : Sparse.Tree} (callEq : sc = tc)
    (sourceAt : sb p.location.1 = some st) (targetAt : tb p.location.1 = some tt)
    (related : ProtectedWrite.SparseTreeEqual sc .forwards st tt)
    (sourceStable : Materialized p sc st) (entries : ReadEntries p sc st tt)
    (sourceRead : sb.read sc p = some sb') :
    sb' = sb ∧ tb.read tc p = some tb := by
  subst tc
  have sourceTag := tag_present sourceAt sourceRead
  have keys := metadata related
  have targetTag : (tt.map Sparse.Item.info).any (fun info => info.tag == p.tag) = true := by
    rw [(tag_queries p.tag (tt.map Sparse.Item.info)).1, ← keys,
      ← (tag_queries p.tag (st.map Sparse.Item.info)).1, sourceTag]
  have paths : Sparse.tagPath (st.map Sparse.Item.info) p.tag =
      Sparse.tagPath (tt.map Sparse.Item.info) p.tag := by
    rw [(tag_queries p.tag (st.map Sparse.Item.info)).2,
      (tag_queries p.tag (tt.map Sparse.Item.info)).2, keys]
  have targetStable : Materialized p sc tt := by
    intro b mem off inside
    obtain ⟨a, inSource, samePath, sameProtector⟩ := target_item keys mem
    obtain ⟨oldSource, sourceOld, sourceStep⟩ := sourceStable a inSource off inside
    obtain ⟨oldTarget, targetOld, compatible⟩ := entries a inSource b mem samePath off inside
    refine ⟨oldTarget, targetOld, ?_⟩
    have sourceEffective : a.effective off = oldSource := by simp [Sparse.Item.effective, sourceOld]
    have targetEffective : b.effective off = oldTarget := by simp [Sparse.Item.effective, targetOld]
    have sourceAt : applyAccessPerm .read
        (accessRelation a.info.path (Sparse.tagPath (st.map Sparse.Item.info) p.tag))
        (protectorActive sc a.info.protector) (a.effective off) = some (a.effective off) := by
      simpa only [Sparse.Item.readAt, sourceEffective] using sourceStep
    have access := read_entry compatible sourceAt
    simpa only [Sparse.Item.readAt, ← samePath, ← sameProtector, ← paths, targetEffective] using access
  exact ⟨Option.some.inj (sourceRead.symm.trans (read_blocks sourceAt sourceTag sourceStable)),
    read_blocks targetAt targetTag targetStable⟩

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

/-- The source premise is reducibility at the actual copy redex. It is
independent of the target successor. -/
theorem match_directional (names : Names)
    {targetProgram sourceProgram : CallResource.Simulation.Program.Table}
    {scalar : OpenCall.ScalarRel} {maps : Maps} {t s next : Sparse.State}
    {p q : Sparse.Place} {st tt : Sparse.Tree} {out : Source.Expr} {spawned : List Source.Expr}
    {ht hs : Source.HeadRelation} (boundT : Source.HeadBounds ht) (boundS : Source.HeadBounds hs)
    (size : q.size = p.size) (positive : p.size ≠ 0)
    (sourceAt : s.blocks p.location.1 = some st) (targetAt : t.blocks p.location.1 = some tt)
    (sourceStable : Materialized p s.calls st) (entries : ReadEntries p s.calls st tt)
    (publicAt : PublicRange maps s p)
    (safe : ∃ result after children, Source.PrimStep hs (.copy (.place p)) s result after children)
    (actual : Source.PrimStep ht (.copy (.place q)) t out next spawned) (frame : IProp GF) :
    ⊢ WithPublicHeap names targetProgram sourceProgram scalar maps t s ∗
      PublicScalar.Related names.borrow.tags names.publicCalls
        (.pointer q.location q.tag) (.pointer p.location p.tag) ∗ frame -∗
      ∃ vt : Sparse.Value, ∃ vs : Sparse.Value, ∃ back : Sparse.State,
        ⌜out = .val vt ∧ spawned = [] ∧ next = t ∧ back = s ∧
          Source.PrimStep hs (.copy (.place p)) s (.val vs) back []⌝ ∗
        WithPublicHeap names targetProgram sourceProgram scalar maps next back ∗
        Results names.borrow.tags names.publicCalls vt vs ∗ frame := by
  simp only [WithPublicHeap, Interp, World]
  iintro ⟨⟨⟨#programs, ⟨%state, calls, views⟩, publicCalls, taint⟩, #heap⟩, #pointer, frame⟩
  ihave ⟨%same, _⟩ := PublicScalar.pointer_source $$ pointer
  have samePlace : q = p := by
    cases p
    cases q
    cases same
    cases size
    rfl
  subst q
  obtain ⟨outS, back, spawnedS, sourceStep⟩ := safe
  obtain ⟨vs, sourceCopy, rfl, rfl⟩ :=
    (Source.prim_step_copy_iff boundS _ _ _ outS spawnedS).mp sourceStep
  obtain ⟨vt, targetCopy, rfl, rfl⟩ := (Source.prim_step_copy_iff boundT _ _ _ out spawned).mp actual
  obtain ⟨scanS, sb, borrowS, backEq⟩ :=
    (Sparse.State.copy_positive_iff _ _ _ _ positive).mp sourceCopy
  obtain ⟨scanT, tb, borrowT, nextEq⟩ :=
    (Sparse.State.copy_positive_iff _ _ _ _ positive).mp targetCopy
  have trees : ProtectedWrite.SparseTreeEqual s.calls .forwards st tt := by
    simpa only [sourceAt, targetAt, ProtectorEnd.BlockEqual] using state.blocks p.location.1
  obtain ⟨rfl, targetBorrow⟩ :=
    read_transfer state.calls sourceAt targetAt trees sourceStable entries borrowS
  cases (Option.some.inj (borrowT.symm.trans targetBorrow))
  have backEq' : back = s := backEq
  have nextEq' : next = t := nextEq
  subst back next
  ihave ⟨%other, %scan, results⟩ := read_range (GF := GF)
    (tags := names.borrow.tags) (publicCalls := names.publicCalls) publicAt scanT $$ heap
  cases Option.some.inj (scan.symm.trans scanS)
  iexists vt, vs, s
  iframe programs %state calls views publicCalls taint heap results frame
  exact pure_intro ⟨rfl, rfl, rfl, rfl, sourceStep⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy
