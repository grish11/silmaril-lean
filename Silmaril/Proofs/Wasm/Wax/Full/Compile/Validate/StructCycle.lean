module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.StructCycle.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs
import Silmaril.Wasm.Wax.Full.Compile.Validate.TypeSection.Thms
import Silmaril.Wasm.Wax.Full.Compile.Validate.Types.Thms

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.StructCycle

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Validate
open Binary.Decode.NumericGroups Validate.StructCycle

private theorem scalar (t : Wasm.NumType) : valIdx (value t) = [] ∧ (value t).proposals = [] := by
  cases t <;> rename_i u <;> cases u <;> exact ⟨rfl, rfl⟩

private theorem numeric (ss : List Signature) (E : TypeEnv) (base : Nat) (tail : List Target.BRecType) :
    GroupsOk E base ((ss.map single).map eraseRec ++ tail) ↔ GroupsOk E (base + ss.length) tail := by
  induction ss generalizing base with
  | nil => simp
  | cons s ss ih =>
    have h : (eraseRec (single s)).size = 1 := by simp [eraseRec, single, Binary.MultiFnFrame.shellRec]
    simp only [List.map_cons, List.cons_append, GroupsOk, h, ih, List.length_cons]
    rw [show base + 1 + ss.length = base + (ss.length + 1) by omega]
    refine ⟨fun hh => hh.2.2, fun hh => ⟨?_, ?_, hh⟩⟩
    · intro j hj
      obtain rfl : j = 0 := by omega
      constructor <;> simp [eraseRec, eraseSub, single, Binary.MultiFnFrame.shellRec,
        subIdx, List.flatMap_map, (scalar _).1, ContDefOk, SuperExtOk]
    · intro j hj
      obtain rfl : j = 0 := by simp [h] at hj; omega
      apply descriptorClauseOk_of_none <;> simp [eraseRec, eraseSub, single, Binary.MultiFnFrame.shellRec]

private theorem erased (edges : List Nat) : eraseRec (group edges) = group edges := by
  simp [eraseRec, group, Function.comp_def, eraseSub, StructPair.member]

private theorem block (edges : List Nat) (E : TypeEnv) (base : Nat) (tail : List Target.BRecType) :
    GroupsOk E base (eraseRec (group edges) :: tail) ↔
      (∀ i ∈ edges, i < base + edges.length) ∧ GroupsOk E (base + edges.length) tail := by
  have len : (group edges).size = edges.length := by simp [group]
  rw [erased, GroupsOk]
  simp only [len]
  constructor
  · rintro ⟨hm, _, ht⟩
    refine ⟨?_, ht⟩
    intro i hi
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
    have h := (hm j hj).refsInScope
    simpa [group, StructPair.member, subIdx, storageIdx, valIdx, heapIdx] using h
  · rintro ⟨hm, ht⟩
    refine ⟨?_, ?_, ht⟩
    · intro j hj
      have h := hm edges[j] (List.getElem_mem hj)
      constructor <;> simp [group, StructPair.member, subIdx, storageIdx, valIdx, heapIdx,
        ContDefOk, SuperExtOk, h]
    · intro j hj
      apply descriptorClauseOk_of_none <;> simp [group, StructPair.member]

public theorem checkTypes_iff (pre post : List Signature) (edges : List Nat) :
    checkTypes (types pre post edges) = .ok () ↔ ∀ i ∈ edges, i < pre.length + edges.length := by
  rw [checkTypes_ok_iff, TypeSectionOk]
  have end_ok (E : TypeEnv) (b : Nat) : GroupsOk E b ((post.map single).map eraseRec) := by
    simpa using (numeric post E b []).2 trivial
  simp only [types, List.map_append, List.map_cons, numeric, Nat.zero_add, block, end_ok, and_true]

private theorem verdict (pre post : List Signature) (edges : List Nat) (cd : Bool) :
    checkModule { types := types pre post edges } cd =
      match checkTypes (types pre post edges) with
      | .ok () => .ok
      | .error msg => .invalid msg := by
  have hs (s : Signature) : (single s).toList.flatMap (·.2.proposals) = [] := by
    simp [single, Binary.MultiFnFrame.shellRec, Target.SubType.proposals, Target.CompType.proposals,
      List.flatMap_map, (scalar _).2]
  have hm (i : Nat) : (StructPair.member i).proposals = [] := rfl
  have hp : ({ types := types pre post edges } : Target.Module).proposals = [] := by
    simp [Target.Module.proposals, types, group, List.flatMap_map, hm, hs]
  have hd (c : Ctx) : checkDecls { types := types pre post edges } c = .ok () := rfl
  simp only [checkModule, hp, checkCovered]
  cases checkTypes (types pre post edges) <;>
    simp [moduleUncovered, moduleExprs, hd, checkCodes, bind, Except.bind]

public theorem checkModule_iff (pre post : List Signature) (edges : List Nat) (cd : Bool) :
    checkModule { types := types pre post edges } cd = .ok ↔
      ∀ i ∈ edges, i < pre.length + edges.length := by
  rw [verdict, ← checkTypes_iff pre post edges]
  cases checkTypes (types pre post edges) <;> simp

public theorem rejects (pre post : List Signature) (edges : List Nat) (cd : Bool)
    {i : Nat} (hi : i ∈ edges) (hout : pre.length + edges.length ≤ i) :
    ∃ msg, checkTypes (types pre post edges) = .error msg ∧
      checkModule { types := types pre post edges } cd = .invalid msg := by
  rw [verdict]
  cases he : checkTypes (types pre post edges) with
  | ok u => have := (checkTypes_iff pre post edges).1 he i hi; omega
  | error msg => exact ⟨msg, rfl, rfl⟩

public theorem cycle_ok (pre post : List Signature) (n : Nat) (hn : 2 ≤ n) (cd : Bool) :
    checkTypes (cycle pre post n hn) = .ok () ∧
      checkModule { types := cycle pre post n hn } cd = .ok := by
  rw [cycle, checkTypes_iff, checkModule_iff, and_self]
  intro i hi
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
  simpa [targets, next] using Nat.mod_lt (j + 1) (show 0 < n by omega)

public theorem cycle_two (pre post : List Signature) :
    cycle pre post 2 (by decide) = StructPair.types pre post (pre.length + 1) pre.length := by
  rfl

private abbrev flat (gs : List Target.BRecType) := (TypeEnv.ofGroups gs).types.toList

private theorem singles_length (ss : List Signature) : (flat (ss.map single)).length = ss.length := by
  simp [flat, TypeEnv.ofGroups, List.length_flatMap, single, Binary.MultiFnFrame.shellRec,
    eraseRec, Function.comp_def]

private theorem table (pre post : List Signature) (edges : List Nat) :
    flat (types pre post edges) =
      flat (pre.map single) ++ edges.map StructPair.member ++ flat (post.map single) := by
  simp only [flat, TypeEnv.ofGroups, types, List.map_append, List.map_cons, erased]
  simp [group, Function.comp_def]

public theorem counts (pre post : List Signature) (n : Nat) (hn : 2 ≤ n) :
    (cycle pre post n hn).length = pre.length + 1 + post.length ∧
      (TypeEnv.ofGroups (cycle pre post n hn)).types.size = pre.length + n + post.length := by
  constructor
  · simp [cycle, types]; omega
  · change (flat (types pre post (targets pre.length n))).length = _
    rw [table]
    simp only [List.length_append, singles_length, targets, List.length_map, List.length_range]

private theorem lookup (pre post : List Signature) (n : Nat) (hn : 2 ≤ n) (j : Nat) (hj : j < n) :
    (TypeEnv.ofGroups (cycle pre post n hn)).types[pre.length + j]? =
      some (StructPair.member (next pre.length n j)) := by
  rw [← Array.getElem?_toList]
  change (flat (types pre post (targets pre.length n)))[pre.length + j]? = _
  rw [table, List.append_assoc, List.getElem?_append_right (by rw [singles_length]; omega),
    singles_length, Nat.add_sub_cancel_left, List.getElem?_append_left (by simpa [targets] using hj)]
  simp [targets, hj]

public theorem edge (pre post : List Signature) (n : Nat) (hn : 2 ≤ n) (j : Nat) (hj : j < n) :
    let base := pre.length
    let t := next base n j
    let env := TypeEnv.ofGroups (cycle pre post n hn)
    t = (if j + 1 < n then base + (j + 1) else base) ∧
      base ≤ t ∧ t < base + n ∧ t ≠ base + j ∧
      env.types[base + j]? = some (StructPair.member t) ∧
      env.types[t]? = some (StructPair.member (next base n ((j + 1) % n))) := by
  have hk := Nat.mod_lt (j + 1) (show 0 < n by omega)
  have ht : next pre.length n j = if j + 1 < n then pre.length + (j + 1) else pre.length := by
    split
    · rename_i h
      rw [next, Nat.mod_eq_of_lt h]
    · simp [next, show j + 1 = n by omega]
  refine ⟨ht, by unfold next; omega, by unfold next; omega, ?_, lookup pre post n hn j hj,
    lookup pre post n hn _ hk⟩
  rw [ht]
  split <;> omega

public theorem suffix (pre post : List Signature) (edges : List Nat) (j : Nat) :
    (TypeEnv.ofGroups (types pre post edges)).types[pre.length + edges.length + j]? =
      (TypeEnv.ofGroups (post.map single)).types[j]? := by
  rw [← Array.getElem?_toList, ← Array.getElem?_toList]
  change (flat (types pre post edges))[pre.length + edges.length + j]? = (flat (post.map single))[j]?
  rw [table, List.getElem?_append_right (by
    simp only [List.length_append, singles_length, List.length_map]
    omega)]
  simp only [List.length_append, singles_length, List.length_map, Nat.add_sub_cancel_left]

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.StructCycle
