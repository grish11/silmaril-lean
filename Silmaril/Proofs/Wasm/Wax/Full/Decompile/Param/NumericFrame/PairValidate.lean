module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Validate
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.PairResolve
import Silmaril.Wasm.Wax.Full.Compile.Validate.TypeSection.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Two

open Silmaril.Wasm.Wax.Full Validate Decompile.Param NumericBody

variable (P : Pair) (a b : List Target.BInstr) (cd : Bool)

private theorem select (t : Wasm.IntType) :
    (moduleCtx (resolved P a b) cd).funcType? (tyNum t) =
      some ((P.params t).map bval, [bval t]) := by
  cases t <;> simp [Ctx.funcType?, moduleCtx, TypeEnv.ofGroups, resolved, groupB, eraseRec,
    eraseSub, sigB, tyNum, sigOf, Pair.frame, Function.comp_def]

private theorem declarations (hn : P.name .i32 ≠ P.name .i64) :
    checkDecls (resolved P a b) (moduleCtx (resolved P a b) cd) = .ok () := by
  let C := moduleCtx (resolved P a b) cd
  have h : C.funcType? 0 = _ := select P a b cd .i32
  have g : C.funcType? 1 = _ := select P a b cd .i64
  have nd : [P.name .i32, P.name .i64].Nodup := by simp [hn]
  change checkDecls _ C = _
  simp only [checkDecls, resolved, List.forIn_cons, List.forIn_nil, h, g, List.map_cons, List.map_nil,
    nd, ↓reduceIte]
  with_unfolding_all rfl

private def entry (t : Wasm.IntType) : Ctx :=
  { moduleCtx (resolved P a b) cd with
    locals := ((P.params t).map bval ++ (P.locals t).map bval).toArray, returns := [bval t] }

private theorem slots (t) : BSlots (P.frame t) P.table (entry P a b cd t) := by
  constructor
  · intro k u hk
    simp only [entry, ← List.map_append, List.getElem?_toArray, List.getElem?_map]
    exact congrArg (Option.map bval) hk
  · intro j G hj
    rcases j with _ | _ | j <;> simp [Pair.table] at hj
    · subst G; exact select P a b cd .i32
    · subst G; exact select P a b cd .i64

theorem validate (hn : P.name .i32 ≠ P.name .i64) {is js u v}
    (h : Stmts (P.frame .i32) P.table is u) (g : Stmts (P.frame .i64) P.table js v)
    (r : ResolvesBodyC 2 (P.frame .i32).slots.length u a)
    (s : ResolvesBodyC 2 (P.frame .i64).slots.length v b) :
    checkModule (resolved P a b) cd = .ok := by
  let m := resolved P a b
  obtain ⟨fa, ta⟩ := body_valid (slots P a b cd .i32) rfl h r ((P.params .i32).map bval).length
  obtain ⟨fb, tb⟩ := body_valid (slots P a b cd .i64) rfl g s ((P.params .i64).map bval).length
  have hf : ∀ c ∈ m.code, fragF2T c.body = true := by simp [m, resolved, fa.fragment, fb.fragment]
  have props : m.proposals = [] := by
    simp [m, Target.Module.proposals, resolved, groupB, sigB, Target.SubType.proposals,
      Target.CompType.proposals, List.flatMap_map, (scalar _).2, fa.proposals, fb.proposals]
  apply (checkModule_ok_iff_bodyB hf).mpr
  refine ⟨.inr (by rw [props]; simp), ?_, declarations P a b cd hn, ?_⟩
  · apply (checkTypes_ok_iff _).mpr
    exact group_ok (P.frame .i32) _ 0 .i32 _ (group_ok (P.frame .i64) _ 1 .i64 [] trivial)
  · intro p hp
    simp [m, resolved] at hp
    rcases hp with rfl | rfl
    · refine ⟨_, _, select P a b cd .i32, ?_, ta⟩
      simp only [List.all_eq_true, List.forall_mem_map]
      intro u _; cases u <;> rfl
    · refine ⟨_, _, select P a b cd .i64, ?_, tb⟩
      simp only [List.all_eq_true, List.forall_mem_map]
      intro u _; cases u <;> rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Two
