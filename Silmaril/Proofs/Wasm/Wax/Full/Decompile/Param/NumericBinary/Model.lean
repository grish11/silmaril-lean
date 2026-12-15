module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBinary.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallValid.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallAst.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericBinary

open Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param NumericBody

private def types := (defaultCheckers.types? {} [⟨[binSubType .i32]⟩, ⟨[binSubType .i64]⟩]).getD []

private def selfType (t : Wasm.IntType) := types.getD (tyNum t) default

private def ctx (m : Wasm.Module) (t : Wasm.IntType) : Context :=
  moduleCtx m (moduleCtx' m types [] [selfType t]) [] [] [] [] []

private def entry (m : Wasm.Module) (t : Wasm.IntType) (nl : Nat) :=
  (ctx m t).funcBody [.num (.int t), .num (.int t)] [.num (.int t)]
    (List.replicate nl ⟨.set, .num (.int t)⟩)

private theorem locals (C : Context) (t : Wasm.IntType) (nl : Nat) :
    localsCheck? tyOkC C (List.replicate nl (.num (.int t))) =
      some (List.replicate nl ⟨.set, .num (.int t)⟩) := by
  induction nl with
  | zero => rfl
  | succ nl ih =>
    have one : localCheck? tyOkC C (.num (.int t)) = some ⟨.set, .num (.int t)⟩ := by
      cases t <;> rfl
    simp only [List.replicate_succ, localsCheck?, one, ih, Option.bind_eq_bind, Option.bind_some]
    rfl

private theorem read_entry (name : String) (t : Wasm.IntType) (nl : Nat) (code : List Wasm.Instr) :
    let m := binaryModule name t nl code
    readFunc m 0 = read (entry m t nl) (.int t) code := by
  let m := binaryModule name t nl code
  let f : Wasm.Func := ⟨tyIdx t, List.replicate nl (.num (.int t)), code⟩
  have hf : m.funcs[0]? = some f := rfl
  have hm : Stack.moduleContext? m = some (ctx m t) := by
    cases t <;> with_unfolding_all rfl
  have hs : Stack.funcState? (ctx m t) f = some ⟨entry m t nl, [], false⟩ := by
    unfold Stack.funcState?
    have hl : localsCheck? tyOkC (ctx m t) f.locals =
        some (List.replicate nl ⟨.set, .num (.int t)⟩) := locals _ _ _
    simp only [hl]
    cases t <;> with_unfolding_all rfl
  change readFunc m 0 = _
  simp only [readFunc, hf, hm, hs, Option.bind_eq_bind, Option.bind_some]
  rfl

variable {m : Wasm.Module} {t : Wasm.IntType} {nl : Nat}

private theorem entry_slots :
    (entry m t nl).locals = List.replicate (2 + nl) ⟨.set, Ty.num (.int t)⟩ := by
  rw [Nat.add_comm, List.replicate_succ, List.replicate_succ]
  rfl

private theorem self_sig (t : Wasm.IntType) :
    funcOfDef? (selfType t) = some
      (.cons (.num (.int t)) (.cons (.num (.int t)) .nil), .cons (.num (.int t)) .nil) := by
  cases t <;> with_unfolding_all rfl

private theorem slot {k : Nat} {u} (h : (entry m t nl).locals[k]? = some ⟨.set, Ty.num u⟩) :
    k < 2 + nl ∧ u = .int t := by
  rw [entry_slots, List.getElem?_replicate] at h
  split at h
  · cases h; exact ⟨by assumption, rfl⟩
  · cases h

private theorem target {j : Nat} {d ps rs} (h : (entry m t nl).funcs[j]? = some d)
    (sig : funcOfDef? d = some (ps, rs)) :
    j = 0 ∧ ps.toList = [Ty.num (.int t), Ty.num (.int t)] := by
  change [selfType t][j]? = some d at h
  have hj := (List.getElem?_eq_some_iff.mp h).1
  simp only [List.length_singleton] at hj
  have : j = 0 := by omega
  subst j
  cases h
  rw [self_sig] at sig
  cases sig
  exact ⟨rfl, rfl⟩

private theorem inputs : IntegerInputs (entry m t nl) where
  localInt _ _ h := ⟨t, (slot h).2⟩
  paramInt _ _ _ _ h sig v hv := by
    rw [(target h sig).2] at hv
    exact ⟨t, by simpa using hv⟩

theorem binary_read_iff (name : String) (t : Wasm.IntType) (nl : Nat) (code : List Wasm.Instr) :
    ∃ C d ps rs, IntegerInputs C ∧
      C.locals = List.replicate (2 + nl) ⟨.set, Ty.num (.int t)⟩ ∧
      C.funcs = [d] ∧ funcOfDef? d = some (ps, rs) ∧
      ps.toList = [Ty.num (.int t), Ty.num (.int t)] ∧ rs.toList = [Ty.num (.int t)] ∧
      ∀ xs ws, readFunc (binaryModule name t nl code) 0 = some (xs, ws) ↔
        Body C (.int t) xs ws ∧ Fold.flattenList xs = code := by
  rw [read_entry]
  exact ⟨entry _ t nl, selfType t, _, _, inputs, entry_slots, rfl, self_sig t, rfl, rfl,
    fun _ _ => read_iff⟩

private theorem index_back {kind} (k : Wasm.Idx kind) :
    (⟨Convert.idx k.toNat⟩ : Wasm.Idx kind) = k := by
  cases k with
  | mk i => exact congrArg Wasm.Idx.mk (Fin.ext (Nat.mod_eq_of_lt i.isLt))

-- Recover both the postfix Core code and the ordinary expression. The
-- signature forces a pair at each call, independently of operand depth.
private theorem tree {a} (h : Value (entry m t nl) a) (ht : a.type = .int t) :
    ∃ e : LCTree t (2 + nl),
      LCTreeTyped [t] e ∧ e.code = a.term.flatten ∧ e.wax = a.wax := by
  induction h with
  | int u b =>
    cases ht
    exact ⟨.lit b, .lit b, rfl, rfl⟩
  | float => cases ht
  | get k u hk =>
    let i : Fin (2 + nl) := ⟨k.toNat, (slot hk).1⟩
    refine ⟨.local i, .local i, ?_, rfl⟩
    change [Wasm.Instr.localGet ⟨Convert.idx k.toNat⟩] = [.localGet k]
    rw [index_back]
  | ibin u o _ _ types l r =>
    cases ht
    obtain ⟨a, ha, ca, wa⟩ := l types.1
    obtain ⟨b, hb, cb, wb⟩ := r types.2
    refine ⟨.bin o a b, .bin o ha hb, ?_, ?_⟩
    · simp [LCTree.code, Operand.ibin, Fold.Term.flatten, Fold.flattenList, Fold.withBodies, ca, cb]
    · simp [LCTree.wax, Operand.ibin, wa, wb]
  | fbin => cases ht
  | call f _ args hf sig params _ _ ih =>
    obtain ⟨hj, hp⟩ := target hf sig
    rw [hp] at params
    have hlen := congrArg List.length params
    simp only [List.length_cons, List.length_nil, List.length_map] at hlen
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp hlen.symm
    simp only [List.map_cons, List.map_nil, List.cons.injEq, Ty.num.injEq, and_true] at params
    obtain ⟨a, ha, ca, wa⟩ := ih x (by simp) params.1.symm
    obtain ⟨b, hb, cb, wb⟩ := ih y (by simp) params.2.symm
    refine ⟨.call f.toNat a b, .call _ (by simp [hj]) ha hb, ?_, ?_⟩
    · simp [LCTree.code, Operand.call, Fold.Term.flatten, Fold.flattenList, Fold.withBodies,
        ca, cb, index_back]
    · simp [LCTree.wax, Operand.call, wa, wb]

private theorem body {xs ws} (h : Body (entry m t nl) (.int t) xs ws) (bound : 2 + nl < 2 ^ 32) :
    ∃ puts e, let f : LCFn := ⟨t, nl, puts, e, bound⟩
      LCFnTyped [t] f ∧ lcCode f = Fold.flattenList xs ∧
      puts.map (fun w => setWax w.1.val w.2.wax) ++ [e.wax] = ws := by
  induction h with
  | last hv ht =>
    obtain ⟨e, he, ce, we⟩ := tree hv ht
    exact ⟨[], e, ⟨by simp, he⟩, by simpa [lcCode, Fold.flattenList] using ce, by simp [we]⟩
  | put k hv hk _ ih =>
    obtain ⟨hi, ht⟩ := slot hk
    obtain ⟨a, ha, ca, wa⟩ := tree hv ht
    obtain ⟨puts, e, ⟨hputs, he⟩, ce, we⟩ := ih
    refine ⟨(⟨k.toNat, hi⟩, a) :: puts, e, ⟨?_, he⟩, ?_, ?_⟩
    · exact List.forall_mem_cons.mpr ⟨ha, hputs⟩
    · simp only [lcCode] at ce
      simp [lcCode, Fold.flattenList, Fold.Term.flatten, Fold.withBodies, index_back,
        List.append_assoc, ca, ce]
    · simp [wa, we]

theorem binary_model {name code xs ws} (bound : 2 + nl < 2 ^ 32)
    (h : readFunc (binaryModule name t nl code) 0 = some (xs, ws)) :
    ∃ f : LCFn, LCTyped [(name, f)] ∧ lcMod [(name, f)] = binaryModule name t nl code ∧
      lcAst [(name, f)] = binaryAst name t nl ws := by
  rw [read_entry] at h
  obtain ⟨hb, hc⟩ := read_iff.mp h
  obtain ⟨puts, e, ht, he, hw⟩ := body hb bound
  let f : LCFn := ⟨t, nl, puts, e, bound⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · simpa [LCTyped, f] using ht
  · change binaryModule name t nl (lcCode f) = _
    exact congrArg (binaryModule name t nl) (he.trans hc)
  · rw [← hw]
    unfold lcAst lcFnField lcWax
    simp only [List.append_assoc]
    rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericBinary
