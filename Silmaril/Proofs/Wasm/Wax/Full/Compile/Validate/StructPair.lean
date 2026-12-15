module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.StructPair.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs
import Silmaril.Wasm.Wax.Full.Compile.Validate.TypeSection.Thms
import Silmaril.Wasm.Wax.Full.Compile.Validate.Types.Thms

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.StructPair

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Validate
open Binary.Decode.NumericGroups Validate.StructPair

private theorem scalar (n : Wasm.NumType) : valIdx (value n) = [] ∧ (value n).proposals = [] := by
  cases n <;> rename_i t <;> cases t <;> exact ⟨rfl, rfl⟩

private theorem plain {E : TypeEnv} {stop x : Nat} {s : Target.BSubType}
    (hs : s.supertype = none) (hc : ∀ y, s.typ ≠ .cont y) :
    TypeDefOk E stop x s ↔ ∀ y ∈ subIdx s, y < stop :=
  ⟨TypeDefOk.refsInScope, fun h =>
    ⟨h, by simp [hs], by simp [hs], by simp [ContDefOk, hc], by simp [SuperExtOk, hs]⟩⟩

private theorem single_step (s : Signature) (E : TypeEnv) (base : Nat) (tail : List Target.BRecType) :
    GroupsOk E base (eraseRec (single s) :: tail) ↔ GroupsOk E (base + 1) tail := by
  let g := eraseRec (single s)
  have len : g.size = 1 := by simp [g, eraseRec, single, Binary.MultiFnFrame.shellRec]
  change GroupsOk E base (g :: tail) ↔ _
  simp only [GroupsOk, len]
  refine ⟨fun h => h.2.2, fun h => ⟨?_, ?_, h⟩⟩
  · intro k hk
    obtain rfl : k = 0 := by omega
    refine (plain ?_ ?_).2 ?_ <;>
      simp [g, eraseRec, eraseSub, single, Binary.MultiFnFrame.shellRec, subIdx, List.flatMap_map,
        (scalar _).1]
  · intro k hk
    obtain rfl : k = 0 := by simp [len] at hk; omega
    apply descriptorClauseOk_of_none <;> simp [g, eraseRec, eraseSub, single, Binary.MultiFnFrame.shellRec]

private theorem numeric_prefix (ss : List Signature) (E : TypeEnv) (base : Nat) (tail : List Target.BRecType) :
    GroupsOk E base ((ss.map single).map eraseRec ++ tail) ↔ GroupsOk E (base + ss.length) tail := by
  induction ss generalizing base with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons, List.cons_append, single_step, ih, List.length_cons]
    rw [Nat.add_right_comm, Nat.add_assoc]

private theorem member_ok (E : TypeEnv) (stop x i : Nat) :
    TypeDefOk E stop x (member i) ↔ i < stop := by
  rw [plain rfl (by simp [member])]
  simp [member, subIdx, storageIdx, valIdx, heapIdx]

private theorem pair_step (E : TypeEnv) (base i j : Nat) (tail : List Target.BRecType) :
    GroupsOk E base (eraseRec (group i j) :: tail) ↔
      i < base + 2 ∧ j < base + 2 ∧ GroupsOk E (base + 2) tail := by
  have he : eraseRec (group i j) = group i j := by simp [group, member, eraseRec, eraseSub]
  rw [he, GroupsOk]
  constructor
  · rintro ⟨hm, _, ht⟩
    exact ⟨(member_ok E _ _ i).1 (hm 0 (by simp [group])),
      (member_ok E _ _ j).1 (hm 1 (by simp [group])), ht⟩
  · rintro ⟨hi, hj, ht⟩
    refine ⟨?_, ?_, ht⟩
    · intro k hk
      have : k = 0 ∨ k = 1 := by simp [group] at hk; omega
      rcases this with rfl | rfl
      · exact (member_ok E _ _ i).2 hi
      · exact (member_ok E _ _ j).2 hj
    · intro k hk
      have : k = 0 ∨ k = 1 := by simp [group] at hk; omega
      rcases this with rfl | rfl <;> apply descriptorClauseOk_of_none <;> simp [group, member]

public theorem checkTypes_iff (pre post : List Signature) (i j : Nat) :
    checkTypes (types pre post i j) = .ok () ↔ i < pre.length + 2 ∧ j < pre.length + 2 := by
  rw [checkTypes_ok_iff, TypeSectionOk]
  simp only [types, List.map_append, List.map_cons, numeric_prefix, Nat.zero_add, pair_step]
  have h (E : TypeEnv) (b : Nat) : GroupsOk E b ((post.map single).map eraseRec) := by
    simpa using (numeric_prefix post E b []).2 trivial
  simp only [h, and_true]

private theorem no_proposals (pre post : List Signature) (i j : Nat) :
    ({ types := types pre post i j } : Target.Module).proposals = [] := by
  have h (s : Signature) : (single s).toList.flatMap (·.2.proposals) = [] := by
    simp [single, Binary.MultiFnFrame.shellRec, Target.SubType.proposals, Target.CompType.proposals,
      List.flatMap_map, (scalar _).2]
  have hg : (group i j).toList.flatMap (·.2.proposals) = [] := rfl
  simp [Target.Module.proposals, types, List.flatMap_map, h, hg]

private theorem verdict (pre post : List Signature) (i j : Nat) (cd : Bool) :
    checkModule { types := types pre post i j } cd =
      match checkTypes (types pre post i j) with
      | .ok () => .ok
      | .error msg => .invalid msg := by
  simp only [checkModule, no_proposals, checkCovered]
  have hd (c : Ctx) : checkDecls { types := types pre post i j } c = .ok () := rfl
  cases checkTypes (types pre post i j) <;>
    simp [moduleUncovered, moduleExprs, hd, checkCodes, bind, Except.bind]

public theorem checkModule_iff (pre post : List Signature) (i j : Nat) (cd : Bool) :
    checkModule { types := types pre post i j } cd = .ok ↔ i < pre.length + 2 ∧ j < pre.length + 2 := by
  rw [verdict, ← checkTypes_iff pre post i j]
  cases checkTypes (types pre post i j) <;> simp

public theorem rejects (pre post : List Signature) (i j : Nat) (cd : Bool)
    (h : pre.length + 2 ≤ i ∨ pre.length + 2 ≤ j) :
    ∃ msg, checkTypes (types pre post i j) = .error msg ∧
      checkModule { types := types pre post i j } cd = .invalid msg := by
  rw [verdict]
  cases he : checkTypes (types pre post i j) with
  | ok u => have := (checkTypes_iff pre post i j).1 he; omega
  | error msg => exact ⟨msg, rfl, rfl⟩

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.StructPair
