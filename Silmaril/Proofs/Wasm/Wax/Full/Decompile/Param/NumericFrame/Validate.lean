module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.ValidateBody
public import Silmaril.Wasm.Wax.Full.Compile.Validate.TypeSection.Defs
import Silmaril.Wasm.Wax.Full.Compile.Validate.TypeSection.Thms
import Silmaril.Wasm.Wax.Full.Compile.Validate.Types.Thms

public section

/-! Check both type declarations and the resolved function using the production module validator. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Validate
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody (Frame)

variable (F : Frame)

theorem scalar (u : Wasm.IntType) : valIdx (bval u) = [] ∧ (bval u).proposals = [] := by
  cases u <;> exact ⟨rfl, rfl⟩

theorem group_ok (E : TypeEnv) (k : Nat) (t : Wasm.IntType) (tail : List Target.BRecType)
    (h : GroupsOk E (k + 1) tail) : GroupsOk E k (eraseRec (groupB F t) :: tail) := by
  have size : (eraseRec (groupB F t)).size = 1 := by simp [eraseRec, groupB]
  simp only [GroupsOk, size]
  refine ⟨?_, ?_, h⟩
  · intro j hj
    obtain rfl : j = 0 := by omega
    constructor <;> simp [eraseRec, eraseSub, groupB, sigB, subIdx, List.flatMap_map, (scalar _).1,
      ContDefOk, SuperExtOk]
  · intro j hj
    obtain rfl : j = 0 := by simp [size] at hj; omega
    apply descriptorClauseOk_of_none <;> simp [eraseRec, eraseSub, groupB]

private theorem proposals (name) {bb} (h : Flat bb) : (payload F name bb).proposals = [] := by
  simp [Target.Module.proposals, payload, groupB, sigB, Target.SubType.proposals,
    Target.CompType.proposals, List.flatMap_map, (scalar _).2, h.proposals]

private theorem select (name bb cd) (t : Wasm.IntType) :
    (moduleCtx (payload F name bb) cd).funcType? (tyNum t) =
      some ((F.params t).map bval, [bval t]) := by
  cases t <;> simp [Ctx.funcType?, moduleCtx, TypeEnv.ofGroups, payload, groupB, eraseRec,
    eraseSub, sigB, tyNum, sigOf, Function.comp_def]

private theorem declarations (name bb cd) :
    checkDecls (payload F name bb) (moduleCtx (payload F name bb) cd) = .ok () := by
  have eq := select F name bb cd F.result
  let C := moduleCtx (payload F name bb) cd
  change C.funcType? _ = _ at eq
  change checkDecls _ C = _
  simp only [checkDecls, payload, List.forIn_cons, List.forIn_nil, eq]
  with_unfolding_all rfl

theorem validate (name cd) {is code bb} (h : Stmts F [F] is code) (r : ResolvesBodyC 1 F.slots.length code bb) :
    checkModule (payload F name bb) cd = .ok := by
  let m := payload F name bb
  let ps := (F.params F.result).map bval
  let rs := [bval F.result]
  let C := { moduleCtx m cd with locals := (ps ++ F.locals.map bval).toArray, returns := rs }
  have ctx : BSlots F [F] C := by
    constructor
    · intro k u hk
      simp only [C, ps, ← List.map_append, List.getElem?_toArray, List.getElem?_map]
      exact congrArg (Option.map bval) hk
    · intro j G hj
      cases j <;> simp at hj
      subst G
      exact select F name bb cd F.result
  obtain ⟨flat, typed⟩ := body_valid ctx rfl h r ps.length
  have hf : ∀ c ∈ m.code, fragF2T c.body = true := by simp [m, payload, flat.fragment]
  apply (checkModule_ok_iff_bodyB hf).mpr
  refine ⟨.inr (by rw [proposals F name flat]; simp), ?_, declarations F name bb cd, ?_⟩
  · apply (checkTypes_ok_iff _).mpr
    exact group_ok F _ 0 .i32 _ (group_ok F _ 1 .i64 [] trivial)
  · intro p hp
    simp [m, payload] at hp
    subst p
    refine ⟨ps, rs, select F name bb cd F.result, ?_, typed⟩
    simp only [List.all_eq_true, List.forall_mem_map]
    intro u _; cases u <;> rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame
