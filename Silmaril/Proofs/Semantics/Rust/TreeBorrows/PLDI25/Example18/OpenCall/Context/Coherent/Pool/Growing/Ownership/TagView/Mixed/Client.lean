module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed.Client

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (Program overwrite seq)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed
open Iris Iris.Algebra Iris.Std Iris.Std.PartialMap Iris.BI ProofMode

attribute [local instance] lexOrd

abbrev address : Location := (1, 0)

private def writer : Sparse.Item :=
  ⟨⟨1, [0], some ⟨0, .strong⟩, .reserved false⟩,
    fun off => if off = 0 then some ⟨.initialized, .reserved false⟩ else none⟩

private def aliasItem (tag : Sparse.NumericTag) : Sparse.Item :=
  ⟨⟨tag, [0], none, .frozen⟩, fun off => if off = 0 then some ⟨.initialized, .frozen⟩ else none⟩

private def tree : Sparse.Tree := [Entry.Allocation.root 0, writer, aliasItem 2, aliasItem 3]

def incoming : Sparse.State :=
  { Entry.Allocation.withCell Sparse.empty 1 (.integer 11) with
    blocks := replaceBlock Sparse.empty.blocks 1 tree
    nextTag := 4 }

private def place : Sparse.Place := ⟨address, 1, 1⟩

private def setZero (item : Sparse.Item) (permission : Permission) : Sparse.Item :=
  { item with entries := fun off =>
      if off = 0 then some ⟨.initialized, permission⟩ else item.entries off }

private def root' : Sparse.Item := setZero (Entry.Allocation.root 0) .active
private def writer' : Sparse.Item := setZero writer .active
private def firstAlias' : Sparse.Item := setZero (aliasItem 2) .disabled
private def secondAlias' : Sparse.Item := setZero (aliasItem 3) .disabled
private def activeTree : Sparse.Tree := [root', writer', firstAlias', secondAlias']

def activated : Sparse.State :=
  { overwrite incoming address (.integer 17) with blocks := replaceBlock incoming.blocks 1 activeTree }

def final : Sparse.State := overwrite activated address (.integer 23)

private theorem writeItem_zero {calls : List CallId} {item : Sparse.Item} {perm : Permission}
    (step : ProtectedWrite.writeAt calls [0, 1] item 0 = some ⟨.initialized, perm⟩) :
    ProtectedWrite.writeItem calls [0, 1] [0] item = some (setZero item perm) := by
  simp [ProtectedWrite.writeItem, step, setZero]
  funext off
  by_cases eq : off = 0 <;> simp [eq, step]

private theorem setZero_repeat (item : Sparse.Item) (p : Permission) :
    setZero (setZero item p) p = setZero item p := by
  suffices (fun off : Int => if off = 0 then some ⟨.initialized, p⟩ else
    (setZero item p).entries off) = (setZero item p).entries by
    simpa only [setZero] using congrArg (fun entries => Sparse.Item.mk item.info entries) this
  funext off
  by_cases h : off = 0 <;> simp [setZero, h]

private theorem initial_write : ProtectedWrite.write tree incoming.calls place = some activeTree := by
  change List.mapM (ProtectedWrite.writeItem [0] [0, 1] [0]) tree = some activeTree
  have a : ProtectedWrite.writeAt [0] [0, 1] (Entry.Allocation.root 0) 0 =
      some ⟨.initialized, .active⟩ := rfl
  have b : ProtectedWrite.writeAt [0] [0, 1] writer 0 = some ⟨.initialized, .active⟩ := by
    unfold ProtectedWrite.writeAt
    apply (applyAccessPerm_eq_some_iff ..).mpr
    refine ⟨rfl, ⟨fun _ => .inl rfl, fun _ => rfl⟩, ?_⟩
    intro _ _ different
    cases different
  have c : ProtectedWrite.writeAt [0] [0, 1] (aliasItem 2) 0 =
      some ⟨.initialized, .disabled⟩ := rfl
  have d : ProtectedWrite.writeAt [0] [0, 1] (aliasItem 3) 0 =
      some ⟨.initialized, .disabled⟩ := rfl
  simp [tree, activeTree, root', writer', firstAlias', secondAlias', List.mapM_cons,
    writeItem_zero a, writeItem_zero b, writeItem_zero c, writeItem_zero d]

private theorem active_write : ProtectedWrite.write activeTree activated.calls place = some activeTree := by
  change List.mapM (ProtectedWrite.writeItem [0] [0, 1] [0]) activeTree = some activeTree
  have a : ProtectedWrite.writeAt [0] [0, 1] root' 0 = some ⟨.initialized, .active⟩ := rfl
  have b : ProtectedWrite.writeAt [0] [0, 1] writer' 0 = some ⟨.initialized, .active⟩ := by
    unfold ProtectedWrite.writeAt
    apply (applyAccessPerm_eq_some_iff ..).mpr
    refine ⟨rfl, ⟨fun _ => .inl rfl, fun _ => rfl⟩, ?_⟩
    intro _ _ different
    cases different
  have c : ProtectedWrite.writeAt [0] [0, 1] firstAlias' 0 = some ⟨.initialized, .disabled⟩ := rfl
  have d : ProtectedWrite.writeAt [0] [0, 1] secondAlias' 0 = some ⟨.initialized, .disabled⟩ := rfl
  have a' : ProtectedWrite.writeItem [0] [0, 1] [0] root' = some root' := by
    simpa only [root', setZero_repeat] using writeItem_zero a
  have b' : ProtectedWrite.writeItem [0] [0, 1] [0] writer' = some writer' := by
    simpa only [writer', setZero_repeat] using writeItem_zero b
  have c' : ProtectedWrite.writeItem [0] [0, 1] [0] firstAlias' = some firstAlias' := by
    simpa only [firstAlias', setZero_repeat] using writeItem_zero c
  have d' : ProtectedWrite.writeItem [0] [0, 1] [0] secondAlias' = some secondAlias' := by
    simpa only [secondAlias', setZero_repeat] using writeItem_zero d
  simp [activeTree, List.mapM_cons, a', b', c', d']

def program : Program := fun _ => none
def doneExpr : Source.Expr := .val [.integer 47]
def privateStore (v : Int) (tail : Source.Expr) : Source.Expr :=
  seq (.write (.place place) (.val [.integer v])) tail

/-- Check both actual steps of the selected thread. The activation advances to
the poison binding, followed by the ordinary binding and source-only store. -/
theorem physical_run :
    Activation.Step program incoming (privateStore 17 (privateStore 23 doneExpr))
      (.inl (seq (.val [.poison]) (privateStore 23 doneExpr))) activated ∧
    Activation.Step program activated (seq (.val [.poison]) (privateStore 23 doneExpr))
      (.inl (privateStore 23 doneExpr)) activated ∧
    Activation.Step program activated (privateStore 23 doneExpr)
      (.inl (seq (.val [.poison]) doneExpr)) final := by
  refine ⟨Activation.literal_store_step_iff.mpr ⟨rfl, rfl, tree, activeTree, rfl, initial_write, rfl⟩,
    ?_, Activation.literal_store_step_iff.mpr ⟨rfl, rfl, activeTree, activeTree, rfl, active_write, ?_⟩⟩
  · exact Or.inl ⟨privateStore 23 doneExpr,
      ⟨[], _, _, rfl, rfl, .pure (.letPS (r := .val [.poison]) rfl)⟩, rfl⟩
  · suffices replaceBlock activated.blocks 1 activeTree = activated.blocks by
      simp [final, this, overwrite]
    funext block
    by_cases atBlock : block = 1 <;> simp [activated, replaceBlock, atBlock]

private theorem active_owns : ActiveControl activated address 1 (.integer 17) := by
  refine ⟨rfl, activeTree, writer', rfl, rfl, rfl, ?_⟩
  intro item mem
  change _ ∈ ([root', writer', firstAlias', secondAlias'] : Sparse.Tree).map _ at mem
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, _root_.or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> first | rfl | exact True.intro

private theorem public_owns {tag : Sparse.NumericTag} (aliasTag : tag = 2 ∨ tag = 3) :
    PublicControl activated address tag (.integer 11) := by
  intro t atTree item mem tagAt live
  have atBlock : activated.blocks address.1 = some activeTree := rfl
  rw [atBlock] at atTree
  cases atTree
  change _ ∈ ([root', writer', firstAlias', secondAlias'] : Sparse.Tree) at mem
  simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · change 0 = tag at tagAt
    rcases aliasTag with rfl | rfl <;> cases tagAt
  · change 1 = tag at tagAt
    rcases aliasTag with rfl | rfl <;> cases tagAt
  all_goals exact (live rfl rfl).elim

abbrev firstTag : Table := Iris.Std.insert ∅ 1 .active
abbrev secondTag : Table := Iris.Std.insert firstTag 2 .publicTag
abbrev tags : Table := Iris.Std.insert secondTag 3 .publicTag

abbrev selected : HeapView.Contents := byteAt 0 (.integer 17)
abbrev aliases : HeapView.Contents := byteAt 0 (.integer 11)

abbrev firstView : HeapView.Map := Iris.Std.insert ∅ (1, 1) selected
abbrev secondView : HeapView.Map := Iris.Std.insert firstView (2, 1) aliases
abbrev views : HeapView.Map := Iris.Std.insert secondView (3, 1) aliases

private theorem key_data {tag : Sparse.NumericTag} {block : Block} {bytes : HeapView.Contents}
    (atKey : get? views (tag, block) = some bytes) :
    block = 1 ∧ ((tag = 1 ∧ bytes = selected) ∨ ((tag = 2 ∨ tag = 3) ∧ bytes = aliases)) := by
  simp [views, secondView, firstView, LawfulPartialMap.get?_insert_some_iff, get?_empty] at atKey
  rcases atKey with ⟨⟨t, b⟩, h⟩ | ⟨_, ⟨⟨t, b⟩, h⟩ | ⟨_, ⟨t, b⟩, h⟩⟩
  · exact ⟨b.symm, .inr ⟨.inr t.symm, h.symm⟩⟩
  · exact ⟨b.symm, .inr ⟨.inl t.symm, h.symm⟩⟩
  · exact ⟨b.symm, .inl ⟨t.symm, h.symm⟩⟩

private theorem byte_data {off : Int} {value byte : Sparse.Scalar}
    (seen : get? (byteAt 0 byte) off = some value) : off = 0 ∧ value = byte := by
  by_cases same : off = 0
  · subst off
    exact ⟨rfl, (Option.some.inj ((get?_insert_eq rfl).symm.trans seen)).symm⟩
  · rw [byteAt, get?_insert_ne (Ne.symm same), get?_empty] at seen
    contradiction

private theorem projected : Projects tags views activated := by
  constructor
  · intro tag block bytes seen
    obtain ⟨_, ⟨rfl, _⟩ | ⟨rfl | rfl, _⟩⟩ := key_data seen
    · exact ⟨.active, rfl, by simp⟩
    · exact ⟨.publicTag, rfl, by simp⟩
    · exact ⟨.publicTag, rfl, by simp⟩
  · intro _ _ _ _ _ one two
    exact (key_data one).1.trans (key_data two).1.symm
  · intro tag loc value kind atKind seen
    rcases loc with ⟨b, off⟩
    cases atKey : get? views (tag, b) with
    | none => simp [viewByte, atKey] at seen
    | some bytes =>
      have entry : get? bytes off = some value := by simpa [viewByte, atKey] using seen
      obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨aliasTag, rfl⟩⟩ := key_data atKey
      · obtain ⟨rfl, rfl⟩ := byte_data entry
        cases Option.some.inj (atKind.symm.trans (show get? tags 1 = some .active from rfl))
        exact active_owns
      · obtain ⟨rfl, rfl⟩ := byte_data entry
        have pub : get? tags tag = some .publicTag := by rcases aliasTag with rfl | rfl <;> rfl
        cases Option.some.inj (atKind.symm.trans pub)
        exact public_owns aliasTag

private theorem interpreted : Interpretation tags views views activated activated := by
  refine ⟨?_, projected, projected, fun _ _ => rfl⟩
  intro tag kind found
  have bound : tag < activated.nextTag := by
    simp [tags, secondTag, firstTag, LawfulPartialMap.get?_insert_some_iff, get?_empty] at found
    rcases found with ⟨rfl, _⟩ | ⟨_, ⟨rfl, _⟩ | ⟨_, rfl, _⟩⟩ <;> decide
  exact ⟨bound, bound⟩

private theorem separated : PrivateSeparated tags views 1 address.1 := by
  intro tag bytes different found
  obtain ⟨_, ⟨same, _⟩ | ⟨aliasTag, _⟩⟩ := key_data found
  · exact (different same).elim
  · rcases aliasTag with rfl | rfl <;> rfl

variable {GF : BundledGFunctors} [TagView.Resource GF] [HeapView.Resource GF]
local bi (IProp GF)

omit [HeapView.Resource GF] in
private theorem allocate_tags :
    ⊢ |==> ∃ name, Authority (GF := GF) name tags ∗ Fragment name 1 .active ∗
      Fragment name 2 .publicTag ∗ Fragment name 3 .publicTag := by
  have empty : ⊢ |==> ∃ name, Authority (GF := GF) name (∅ : Table) := ghost_map_alloc_empty
  imod empty with ⟨%name, auth⟩
  imod TagView.insert (tag := 1) (next := .active) (kinds := ∅) rfl iprop(emp)
    $$ [$auth] with ⟨auth, active, _⟩
  imod TagView.insert (tag := 2) (next := .publicTag) (kinds := firstTag) rfl iprop(emp)
    $$ [$auth] with ⟨auth, first, _⟩
  imod TagView.insert (tag := 3) (next := .publicTag) (kinds := secondTag) rfl iprop(emp)
    $$ [$auth] with ⟨auth, second, _⟩
  imodintro
  iexists name
  iframe auth active first second

omit [TagView.Resource GF] in
private theorem allocate_views :
    ⊢ |==> ∃ name, ghost_map_auth (GF := GF) name (.own 1) views ∗
      ghost_map_elem name (.own 1) (1, 1) selected ∗ ghost_map_elem name .discard (2, 1) aliases ∗
      ghost_map_elem name .discard (3, 1) aliases := by
  imod (ghost_map_alloc_empty (H := HeapView.ViewMap) (V := HeapView.Contents)) with ⟨%name, auth⟩
  imod ghost_map_insert (m := (∅ : HeapView.Map)) (1, 1) selected rfl $$ auth with ⟨auth, full⟩
  imod ghost_map_insert_persist (m := firstView) (2, 1) aliases rfl $$ auth with ⟨auth, first⟩
  imod ghost_map_insert_persist (m := secondView) (3, 1) aliases rfl $$ auth with ⟨auth, second⟩
  imodintro
  iexists name
  iframe auth full first second

/-- Allocate the mixed authorities and fragments at the physically Active
state. The source-only store changes the full fragment at the single selected
key and retains both stale public fragments on that same address. -/
theorem allocated_run :
    ⊢ |==> ∃ tn gt gs,
      ⌜activated.heap address = some (.integer 17) ∧ final.heap address = some (.integer 23) ∧
        (final.blocks 1).map (fun items => items.map (·.effective 0)) =
          some [⟨.initialized, .active⟩, ⟨.initialized, .active⟩,
            ⟨.initialized, .disabled⟩, ⟨.initialized, .disabled⟩]⌝ ∗
      Views (GF := GF) tn gt gs tags views (writeByte views 1 address (.integer 23)) activated final ∗
      Fragment tn 1 .active ∗ Fragment tn 2 .publicTag ∗ Fragment tn 3 .publicTag ∗
      ghost_map_elem gt (.own 1) (1, 1) selected ∗
      ghost_map_elem gs (.own 1) (1, 1) (byteAt 0 (.integer 23)) ∗
      ghost_map_elem gs .discard (2, 1) aliases ∗ ghost_map_elem gs .discard (3, 1) aliases := by
  imod allocate_tags with ⟨%tn, tags, writer, tagTwo, tagThree⟩
  imod allocate_views with ⟨%gt, target, targetFull, _, _⟩
  imod allocate_views with ⟨%gs, source, sourceFull, aliasTwo, aliasThree⟩
  have valid := interpreted
  ihave world : Views tn gt gs tags views views activated activated $$ [tags target source]
  · iunfold Views
    iframe tags target source %valid
  imod store (loc := address) separated (Or.inr rfl) physical_run.2.2
    iprop(Fragment tn 2 .publicTag ∗ Fragment tn 3 .publicTag ∗
      ghost_map_elem gt (.own 1) (1, 1) selected ∗ ghost_map_elem gs .discard (2, 1) aliases ∗
      ghost_map_elem gs .discard (3, 1) aliases)
    $$ [$world $writer $sourceFull $tagTwo $tagThree $targetFull $aliasTwo $aliasThree]
    with ⟨world, writer, sourceFull, tagTwo, tagThree, targetFull, aliasTwo, aliasThree⟩
  imodintro
  iexists tn, gt, gs
  iframe world writer sourceFull tagTwo tagThree targetFull aliasTwo aliasThree
  ipureintro
  refine ⟨rfl, rfl, ?_⟩
  have two : firstAlias'.effective 0 = ⟨.initialized, .disabled⟩ :=
    alias_disabled interpreted (other := 2) rfl rfl physical_run.2.2 rfl (by simp [activeTree]) rfl
  have three : secondAlias'.effective 0 = ⟨.initialized, .disabled⟩ :=
    alias_disabled interpreted (other := 3) rfl rfl physical_run.2.2 rfl (by simp [activeTree]) rfl
  change some [root'.effective 0, writer'.effective 0, firstAlias'.effective 0,
    secondAlias'.effective 0] = _
  rw [two, three]
  rfl

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed.Client
