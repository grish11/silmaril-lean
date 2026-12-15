module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericSource.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DFn.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CExprText.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.CExprLCall.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.CExprText.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.CExprParse.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericSource

open Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full.Decompile.Param
open NumericBody CExprParse FnBodyRoundTrip CExprLCall

variable {C : Context}

private theorem arguments (args : List Operand)
    (h : ∀ a ∈ args, ∃ e : CExpr, e.wax = a.wax) :
    ∃ es, CExpr.waxs es = args.map Operand.wax := by
  induction args with
  | nil => exact ⟨[], rfl⟩
  | cons a args ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨e, he⟩ := h.1
    obtain ⟨es, hes⟩ := ih h.2
    exact ⟨e :: es, by simp [CExpr.waxs, he, hes]⟩

theorem expression (inputs : IntegerInputs C) {a} (h : Value C a) {t}
    (ht : a.type = .int t) : ∃ e : CExpr, e.wax = a.wax := by
  induction h generalizing t with
  | int u b => exact ⟨.lit u b, rfl⟩
  | float => cases ht
  | get k => exact ⟨.var k.toNat, rfl⟩
  | ibin _ o _ _ types l r =>
    obtain ⟨a, ha⟩ := l types.1
    obtain ⟨b, hb⟩ := r types.2
    exact ⟨.bin o a b, by simp [CExpr.wax, Operand.ibin, ha, hb]⟩
  | fbin => cases ht
  | call f _ args target sig params _ _ ih =>
    obtain ⟨es, he⟩ := arguments args fun a ha => by
      have hi := inputs.paramInt _ _ _ _ target sig
      rw [params] at hi
      obtain ⟨w, hw⟩ := hi _ (List.mem_map_of_mem ha)
      exact ih a ha (Ty.num.inj hw)
    cases es with
    | nil => exact ⟨.nil f.toNat, by simp [CExpr.wax, Operand.call, ← he, CExpr.waxs]⟩
    | cons e es =>
      exact ⟨.call f.toNat e es, by simp [CExpr.wax, Operand.call, ← he, CExpr.waxs]⟩

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
  Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL in
/-- Parse at any cursor with the budget determined by the token array. -/
theorem expr_cursor {ts : Array LToken} (e : CExpr) {p i : Nat} {u : Token} {r : List Token}
    (h : (KL ts).drop i = e.kinds p ++ u :: r) (hu : Stops p u) :
    ∃ x k, frun (expr ts (64 * (ts.size + 1)) p false) i =
        .ok ((x, k), i + (e.kinds p).length) ∧
      relocInstr Loc.dummy x = e.wax ∧ (k = .plain ∨ k = .call) := by
  have size := size_le_kinds p e
  have window := congrArg List.length h
  simp only [KL, List.length_drop, List.length_map, Array.length_toList,
    List.length_append, List.length_cons] at window
  obtain ⟨n, hn⟩ : ∃ n, 64 * (ts.size + 1) = n + 64 * e.size :=
    ⟨64 * (ts.size + 1) - 64 * e.size, by omega⟩
  rw [hn]
  exact frun_expr_c e n p u r i h hu

theorem source (inputs : IntegerInputs C) {t xs ws} (h : Body C (.int t) xs ws) :
    ∃ s ss, fbWax s ss = ws ∧ ∀ x ∈ s :: ss, StmtRT x := by
  induction h with
  | last hv ht =>
    obtain ⟨e, he⟩ := expression inputs hv ht
    exact ⟨eStmt e, [], by simp [fbWax, eStmt, he], by simpa using stmtRT_e e⟩
  | put k hv slot _ ih =>
    obtain ⟨t, ht⟩ := inputs.localInt _ _ slot
    obtain ⟨e, he⟩ := expression inputs hv ht
    obtain ⟨s, ss, hw, hs⟩ := ih
    refine ⟨setStmt k.toNat e, s :: ss, ?_, List.forall_mem_cons.mpr ⟨stmtRT_set _ _, hs⟩⟩
    change setWax _ e.wax :: fbWax s ss = _
    rw [he, hw]

/-- Prepend local declarations numbered from the parameter count.
The resulting cursor covers the entire statement list. -/
theorem declared_source (inputs : IntegerInputs C) {t xs ws} (h : Body C (.int t) xs ws)
    (np nl : Nat) (width : Nat → Wasm.IntType) :
    ∃ s ss, fbWax s ss = (List.range nl).map (fun j => (DStmt.decl (np + j)).wax (width j)) ++ ws ∧
      ∀ x ∈ s :: ss, StmtRT x := by
  obtain ⟨s, ss, hw, hs⟩ := source inputs h
  generalize List.range nl = js
  induction js with
  | nil => exact ⟨s, ss, hw, hs⟩
  | cons j _ ih =>
    obtain ⟨s', ss', hw', hs'⟩ := ih
    refine ⟨declStmt (width j) (np + j), s' :: ss', ?_,
      List.forall_mem_cons.mpr ⟨stmtRT_decl _ _, hs'⟩⟩
    change _ :: fbWax s' ss' = _
    rw [hw']
    rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericSource
