module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Suffix.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint
open Example18
open Example18.OpenCall (Program seq)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation (literal_write_layout)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup (free_effect)
open ProtectedWrite

private theorem mapM_member {α : Type} {f : α → Option α} {old new : List α}
    (run : old.mapM f = some new) {item : α} (member : item ∈ old) :
    ∃ after ∈ new, f item = some after := by
  have aligned := List.mapM_eq_some_iff_forall₂.mp run
  clear run
  induction aligned with
  | nil => simp at member
  | cons step _ ih =>
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨_, .head _, step⟩
    · obtain ⟨after, mem, effect⟩ := ih member
      exact ⟨after, .tail _ mem, effect⟩

private theorem cousin_incomparable {a b : Tag} (rel : accessRelation a b = .cousin) :
    ¬ a <+: b ∧ ¬ b <+: a := by
  unfold accessRelation at rel
  split at rel
  · contradiction
  split at rel
  · contradiction
  split at rel
  · contradiction
  rename_i left right
  exact ⟨fun h => left (List.isPrefixOf_iff_prefix.mpr h),
    fun h => right (List.isPrefixOf_iff_prefix.mpr h)⟩

private theorem witness_blocks_read {tree : Sparse.Tree} {calls : List CallId}
    {via witness : Tag} {off : Int}
    (disabled : DisabledInPractice calls (tree.map (Sparse.Item.project off)) via witness) :
    ∃ item ∈ tree, item.readAt calls via off = none := by
  obtain ⟨_, inTree, path, parent, evidence⟩ := disabled
  obtain ⟨item, member, rfl⟩ := List.mem_map.mp inTree
  change item.info.path = witness at path
  have localRead : (accessRelation item.info.path via).isLocal = true :=
    (accessRelation_isLocal_iff ..).mpr (path.symm ▸ parent)
  have genuine (perm : (item.effective off).permission = .disabled) :
      ∃ blocked ∈ tree, Sparse.Item.readAt blocked calls via off = none :=
    ⟨item, member, by simp [Sparse.Item.readAt, applyAccessPerm, applyAccessPermInner, localRead, perm]⟩
  change IsDisabled calls (tree.map (Sparse.Item.project off)) witness (item.effective off) at evidence
  cases atByte : item.effective off with
  | mk init perm =>
    rw [atByte] at evidence
    cases evidence with
    | initialized => exact genuine (congrArg LazyPermission.permission atByte)
    | lazy reason =>
      cases reason with
      | disabled => exact genuine (congrArg LazyPermission.permission atByte)
      | cousin cousin perm present relation live active _ =>
        obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp present
        have inc := cousin_incomparable relation
        have foreign : (accessRelation other.info.path via).isLocal = false := by
          apply Bool.eq_false_iff.mpr
          intro localOther
          rcases List.prefix_or_prefix_of_prefix ((accessRelation_isLocal_iff ..).mp localOther) parent with first | second
          · exact inc.1 first
          · exact inc.2 second
        change protectorActive calls other.info.protector = true at live
        change other.effective off = ⟨.initialized, .active⟩ at active
        exact ⟨other, otherMem, by
          simp [Sparse.Item.readAt, applyAccessPerm, applyAccessPermInner,
            afterAccessInit, foreign, live, active]⟩

/-- A positive one-byte copy through an issued disabled tag fails on the actual
source state, even when the byte still exists in the heap. -/
theorem copy_none {s : Sparse.State} {tag : Sparse.NumericTag} {loc : Location}
    (disabled : Disabled s tag loc) : s.copy ⟨loc, tag, 1⟩ = none := by
  have borrow : s.blocks.read s.calls ⟨loc, tag, 1⟩ = none := by
    cases found : s.blocks loc.1 with
    | none => simp [Sparse.Blocks.read, found]
    | some tree =>
      have reasons := disabled.2
      rw [found] at reasons
      rcases reasons with missing | ⟨witness, blocked⟩
      · simp only [Sparse.Blocks.read, found, bind, Option.bind_some, missing, Bool.false_eq_true, ite_false]
      · obtain ⟨item, member, refused⟩ := witness_blocks_read blocked
        have itemFails : item.read s.calls (Sparse.tagPath (tree.map Sparse.Item.info) tag)
            (⟨loc, tag, 1⟩ : Sparse.Place).offsets = none := by
          simp [Sparse.Item.read, Sparse.Place.offsets, refused]
        have mapFails : tree.mapM (fun i => i.read s.calls (Sparse.tagPath (tree.map Sparse.Item.info) tag)
              (⟨loc, tag, 1⟩ : Sparse.Place).offsets) = none := by
          cases run : tree.mapM (fun i => i.read s.calls (Sparse.tagPath (tree.map Sparse.Item.info) tag)
              (⟨loc, tag, 1⟩ : Sparse.Place).offsets) with
          | none => rfl
          | some new =>
            obtain ⟨next, _, itemRun⟩ := mapM_member run member
            rw [itemFails] at itemRun
            cases itemRun
        simp [Sparse.Blocks.read, found, mapFails]
  simp [Sparse.State.copy, borrow]

/-- A missing allocation in a valid sparse state has no physical byte at any offset. -/
theorem heap_none_of_block_none {s : Sparse.State} {loc : Location}
    (valid : s.Valid) (missing : s.blocks loc.1 = none) : s.heap loc = none := by
  by_cases emptyByte : s.heap loc = none
  · exact emptyByte
  · obtain ⟨block, off⟩ := loc
    have present := (valid.metadata.sameBlocks block).mpr ⟨off, emptyByte⟩
    simp [Sparse.Blocks.layout, missing] at present

private theorem store_tree_effect {calls : List CallId} {old new : Sparse.Tree} {loc : Location}
    {via : Sparse.NumericTag}
    (run : write old calls ⟨loc, via, 1⟩ = some new) :
    ∃ writer, old.find? (fun item => item.info.tag == via) = some writer ∧
      old.mapM (writeItem calls writer.info.path [loc.2]) = some new := by
  unfold write at run
  simp only [Nat.one_ne_zero, ↓reduceIte] at run
  cases found : old.find? (fun item => item.info.tag == via) with
  | none => simp [found] at run
  | some writer => exact ⟨writer, rfl, by simpa [found, Sparse.Place.offsets] using run⟩

private theorem outside_unchanged {calls : List CallId} {via : Tag} {old new : Sparse.Tree}
    {written watched : Int} (outside : watched ≠ written)
    (run : old.mapM (writeItem calls via [written]) = some new) :
    old.map (Sparse.Item.project watched) = new.map (Sparse.Item.project watched) := by
  have aligned := List.mapM_eq_some_iff_forall₂.mp run
  clear run
  induction aligned with
  | nil => rfl
  | cons effect _ ih =>
    unfold writeItem at effect
    split at effect
    · cases effect
      simp [Sparse.Item.project, Sparse.Item.effective, outside, ih]
    · contradiction

/-- The literal store preserves all outstanding disabled evidence, including
a pseudo-disabled ancestor on the written byte. -/
theorem preserve_store {s s' : Sparse.State} {program : Program} {loc watched : Location}
    {via tag : Sparse.NumericTag} {value : Int} {tail : Source.Expr} {out : Thread}
    (actual : Activation.Step program s
      (seq (.write (.place ⟨loc, via, 1⟩) (.val [.integer value])) tail) out s')
    (disabled : Disabled s tag watched) : Disabled s' tag watched := by
  have layout := literal_write_layout actual
  obtain ⟨_, _, old, new, before, run, rfl⟩ := Activation.literal_store_step_iff.mp actual
  refine ⟨disabled.1, ?_⟩
  by_cases atBlock : watched.1 = loc.1
  · have info : new.map Sparse.Item.info = old.map Sparse.Item.info := by
      have h := congrFun layout loc.1
      simpa [Sparse.Blocks.layout, replaceBlock, before] using h
    have reasons := disabled.2
    rw [atBlock, before] at reasons
    simp only [replaceBlock, atBlock, ite_true, info]
    rcases reasons with missing | ⟨witness, blocked⟩
    · exact .inl missing
    · obtain ⟨writer, _, mapped⟩ := store_tree_effect run
      refine .inr ⟨witness, ?_⟩
      by_cases atByte : watched.2 = loc.2
      · rw [atByte] at blocked ⊢
        exact CallResource.disabled_after_mapped_write (fun _ _ => rfl) mapped blocked
      · rw [← outside_unchanged atByte mapped]
        exact blocked
  · simpa only [replaceBlock, atBlock, ite_false, OpenCall.overwrite] using disabled.2

/-- A successful foreign store genuinely disables the selected non-IM alias
at the written byte. The old numeric lookup fixes the alias path. -/
theorem disabled_by_store {s s' : Sparse.State} {program : Program} {loc : Location}
    {via tag : Sparse.NumericTag} {value : Int} {tail : Source.Expr} {out : Thread}
    {tree : Sparse.Tree} {writer alias : Sparse.Item}
    (actual : Activation.Step program s
      (seq (.write (.place ⟨loc, via, 1⟩) (.val [.integer value])) tail) out s')
    (before : s.blocks loc.1 = some tree)
    (writerAt : tree.find? (fun i => i.info.tag == via) = some writer)
    (aliasAt : tree.find? (fun i => i.info.tag == tag) = some alias)
    (foreign : (accessRelation alias.info.path writer.info.path).isLocal = false)
    (nonIM : (alias.effective loc.2).permission ≠ .reservedIM)
    (issued : tag < s.nextTag) : Disabled s' tag loc := by
  have layout := literal_write_layout actual
  obtain ⟨_, _, old, new, oldAt, run, rfl⟩ := Activation.literal_store_step_iff.mp actual
  cases before.symm.trans oldAt
  obtain ⟨found, lookup, mapped⟩ := store_tree_effect run
  cases writerAt.symm.trans lookup
  obtain ⟨changed, member, effect⟩ := mapM_member mapped (List.mem_of_find?_eq_some aliasAt)
  have info : changed.info = alias.info := by
    unfold writeItem at effect
    split at effect
    · cases effect; rfl
    · contradiction
  have gone : (changed.effective loc.2).permission = .disabled := by
    have applied : writeAt s.calls writer.info.path alias loc.2 = some (changed.effective loc.2) := by
      unfold writeItem at effect
      split at effect
      · rename_i success
        cases effect
        have present : (writeAt s.calls writer.info.path alias loc.2).isSome = true := by
          simpa using success
        cases result : writeAt s.calls writer.info.path alias loc.2 with
        | none => simp [result] at present
        | some perm => simp [Sparse.Item.effective, result]
      · contradiction
    rw [writeAt, Activation.foreign_write foreign] at applied
    split at applied
    · contradiction
    · simpa [nonIM] using congrArg LazyPermission.permission (Option.some.inj applied).symm
  have infos : new.map Sparse.Item.info = tree.map Sparse.Item.info := by
    have h := congrFun layout loc.1
    simpa [Sparse.Blocks.layout, replaceBlock, before] using h
  have path : Sparse.tagPath (tree.map Sparse.Item.info) tag = alias.info.path := by
    simp [Sparse.tagPath, List.find?_map, Function.comp_def, aliasAt]
  refine ⟨issued, ?_⟩
  have parent : alias.info.path <+: Sparse.tagPath (new.map Sparse.Item.info) tag := by
    rw [infos, path]
    exact List.prefix_refl _
  simp only [replaceBlock]
  refine .inr ⟨alias.info.path, _, List.mem_map.mpr ⟨changed, member, rfl⟩,
    congrArg Sparse.ItemInfo.path info, parent, ?_⟩
  change IsDisabled s.calls (new.map (Sparse.Item.project loc.2)) alias.info.path (changed.effective loc.2)
  cases h : changed.effective loc.2 with
  | mk init permission =>
    rw [h] at gone
    change permission = .disabled at gone
    subst permission
    cases init
    · exact .lazy .disabled
    · exact .initialized

/-- Real deallocation preserves all previously issued taint. On its block
the absent-allocation branch replaces any prior witness. -/
theorem preserve_free {s s' : Sparse.State} {loc watched : Location} {via tag : Sparse.NumericTag}
    (actual : PrefixHead (.free (.place ⟨loc, via, 1⟩)) s (.val [.poison]) s' [])
    (disabled : Disabled s tag watched) : Disabled s' tag watched := by
  rw [free_effect actual]
  refine ⟨disabled.1, ?_⟩
  by_cases atBlock : watched.1 = loc.1
  · simp [freeCell, atBlock]
  · simpa only [freeCell, atBlock, ite_false] using disabled.2

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint
