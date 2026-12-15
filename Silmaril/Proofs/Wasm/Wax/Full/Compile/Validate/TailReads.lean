module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.LocalReads.Defs
import Silmaril.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.LocalReads.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.TailReads

open Silmaril.Wasm.Wax.Full Target Validate
open Binary.MultiFnFrame.LocalReads

private theorem finish (C : Ctx) (s : St) (rs : List BValType) :
    C.finish rs s.kill = .ok () := by
  have pop (ts : List BValType) : C.popTs ts s.kill = .ok s.kill := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      change (C.popTs ts s.kill >>= C.popT t) = _
      rw [ih]; rfl
  rw [Ctx.finish, pop]; rfl

private theorem strict (m : Target.Module) (cd : Bool) (u t : BValType) (h : isNumVec t) :
    (moduleCtx m cd).sub u t = true ↔ u = t := by
  cases t <;> cases u <;> first | contradiction | simp [moduleCtx, TypeEnv.closure, TypeEnv.valSub]

private theorem results (m : Target.Module) (cd : Bool) (C : Ctx) (sub : C.sub = (moduleCtx m cd).sub)
    (rs ts : List BValType) (num : ts.all isNumVec) : C.subs rs ts = true ↔ rs = ts := by
  induction ts generalizing rs with
  | nil => cases rs <;> simp [Ctx.subs]
  | cons t ts ih =>
    obtain ⟨ht, hs⟩ := Bool.and_eq_true_iff.mp num
    cases rs <;> simp [Ctx.subs, sub, strict m cd _ t ht, ih _ hs]

private theorem pushes (s : St) (w : BValType) (ts : List BValType) :
    (s.push [w]).push ts = s.push (w :: ts) := by
  simp [St.push, List.reverse_cons, List.append_assoc]

-- The validator pops in the opposite order to the reads.
private theorem pop (m : Target.Module) (cd : Bool) (C : Ctx) (sub : C.sub = (moduleCtx m cd).sub)
    (s : St) (got want : List BValType) (len : got.length = want.length) (num : want.all isNumVec) :
    C.popTs want (s.push got) = if got = want then .ok s else .error "type mismatch" := by
  induction got generalizing s want with
  | nil => cases want <;> first | rfl | contradiction
  | cons a as ih =>
    cases want with
    | nil => contradiction
    | cons b bs =>
      obtain ⟨hb, hs⟩ := Bool.and_eq_true_iff.mp num
      rw [← pushes]
      change (C.popTs _ _ >>= C.popT _) = _
      rw [ih _ bs (by simpa using len) hs]
      by_cases tail : as = bs
      · subst bs
        simp only [↓reduceIte, List.cons.injEq, and_true]
        change (if C.sub a b then Except.ok s else bad "type mismatch") = _
        simp [sub, strict m cd a b hb, bad]
      · simp [tail, bind, Except.bind]

private theorem reads (C : Ctx) (s : St) (xs : List Wasm.LocalIdx) (tail : List BInstr)
    (ps : List BValType) (locals : C.locals = ps.toArray) (num : ps.all isNumVec) :
    checkSeq C s (target xs ++ tail) =
      match xs.mapM (fun i => ps[i.toNat]?) with
      | none => .error "unknown local"
      | some ts => checkSeq C (s.push ts) tail := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    change checkSeq C s (.localGet i.toNat :: (target xs ++ tail)) = _
    rw [checkSeq, List.mapM_cons]
    cases hit : ps[i.toNat]? with
    | none =>
      have load : checkInstr C s (.localGet i.toNat) = .error "unknown local" := by
        simp only [checkInstr, checkFlat, locals, List.getElem?_toArray, hit]; rfl
      rw [load]; rfl
    | some t =>
      have good := List.all_eq_true.mp num t (List.mem_of_getElem? hit)
      have load : checkInstr C s (.localGet i.toNat) = .ok (s.push [t]) := by
        simp only [checkInstr, checkFlat, locals, List.getElem?_toArray, hit]
        cases t <;> first | rfl | contradiction
      simp only [load, bind, Except.bind, Option.bind, ih]
      cases xs.mapM (fun j => ps[j.toNat]?) <;> simp [pushes]

private theorem read_types (ps : List BValType) (xs : List Wasm.LocalIdx) (got : List BValType)
    (inputs : ps.all isNumVec) (h : xs.mapM (fun i => ps[i.toNat]?) = some got) :
    got.length = xs.length ∧ got.all isNumVec := by
  induction xs generalizing got with
  | nil => cases h; exact ⟨rfl, rfl⟩
  | cons i xs ih =>
    rw [List.mapM_cons] at h
    cases hi : ps[i.toNat]? <;> cases hs : xs.mapM (fun j => ps[j.toNat]?) <;>
      simp [hi, hs] at h
    subst got
    obtain ⟨len, num⟩ := ih _ hs
    simp [len, num, List.all_eq_true.mp inputs _ (List.mem_of_getElem? hi)]

private theorem body (m : Target.Module) (cd : Bool) (C : Ctx)
    (xs : List Wasm.LocalIdx) (j : Wasm.FuncIdx) (a ps rs : List BValType)
    (sub : C.sub = (moduleCtx m cd).sub) (loc : C.locals = a.toArray)
    (sig : C.funcSig? j.toNat = some (ps, rs)) (arity : xs.length = ps.length)
    (inputs : a.all isNumVec) (want : ps.all isNumVec) (ret : C.returns.all isNumVec) :
    checkBody C a.length (tailBody xs j) =
      match xs.mapM (fun i => a[i.toNat]?) with
      | none => .error (.invalid "unknown local")
      | some got =>
        if rs ≠ C.returns then .error (.invalid "return_call results do not match")
        else if got ≠ ps then .error (.invalid "type mismatch") else .ok () := by
  have un : uncovered? (tailBody xs j) = none := by
    clear arity
    induction xs with
    | nil => simp [tailBody, target, uncovered?, preorderList, Target.Instr.preorder, covered, specialScope]
    | cons i xs ih =>
      change uncovered? (.localGet i.toNat :: tailBody xs j) = none
      simpa [uncovered?, preorderList, Target.Instr.preorder, covered, plainScope, inScope, specialScope] using ih
  let D := {C with labels := [C.returns]}
  let s : St := {init := Array.ofFn (n := C.locals.size) (·.1 < a.length)}
  have hit : D.funcSig? j.toNat = some (ps, rs) := sig
  simp only [checkBody, un]
  change (match (checkSeq D s (tailBody xs j) >>= D.finish C.returns) with
    | .ok () => (Except.ok () : Except BodyErr Unit) | .error e => Except.error (BodyErr.invalid e)) = _
  rw [tailBody, reads D s xs _ a loc inputs]
  cases h : xs.mapM (fun i => a[i.toNat]?) with
  | none => rfl
  | some got =>
    have res := results m cd D sub rs C.returns ret
    have args := pop m cd D sub s got ps ((read_types a xs got inputs h).1.trans arity) want
    dsimp only
    rw [checkSeq, checkInstr, checkFlat, hit] <;> try {intros; contradiction}
    simp only [show D.returns = C.returns from rfl, args]
    by_cases result : rs = C.returns
    · rw [res.mpr result]
      by_cases same : got = ps <;>
        simp [same, result, bind, Except.bind, pure, Except.pure, checkSeq, finish]
    · have no : D.subs rs C.returns = false := by simpa [Bool.eq_false_iff, res] using result
      simp [no, result, bad, bind, Except.bind]

theorem code (m : Target.Module) (cd : Bool) (k caller callee : Nat)
    (xs : List Wasm.LocalIdx) (j : Wasm.FuncIdx) (a b ps rs : List BValType)
    (decl : m.functions[k]? = some caller) (fn : m.funcTypes[j.toNat]? = some callee)
    (callerSig : (moduleCtx m cd).funcType? caller = some (a, b))
    (calleeSig : (moduleCtx m cd).funcType? callee = some (ps, rs))
    (inputs : a.all isNumVec) (want : ps.all isNumVec) (ret : b.all isNumVec)
    (arity : xs.length = ps.length) :
    checkCode m (moduleCtx m cd) ⟨[], tailBody xs j⟩ k =
      match xs.mapM (fun i => a[i.toNat]?) with
      | none => .error s!"function {m.importCount .func + k}: unknown local"
      | some got =>
        if rs ≠ b then .error s!"function {m.importCount .func + k}: return_call results do not match"
        else if got ≠ ps then .error s!"function {m.importCount .func + k}: type mismatch" else .ok () := by
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp decl
  let C := { moduleCtx m cd with locals := a.toArray, returns := b }
  have hit : C.funcSig? j.toNat = some (ps, rs) := by
    change (m.funcTypes.toArray[j.toNat]? >>= (moduleCtx m cd).funcType?) = _
    simpa [fn] using calleeSig
  have v := body m cd C xs j a ps rs rfl rfl hit arity inputs want ret
  unfold C at v
  simp only [checkCode, getElem!_pos m.functions k lt, eq, callerSig, List.all_nil, List.append_nil, v]
  cases xs.mapM (fun i => a[i.toNat]?) with
  | none => simp [String.append_assoc]; rfl
  | some got =>
    by_cases result : rs = b <;> by_cases args : got = ps <;>
      simp [result, args, String.append_assoc] <;> rfl

theorem checked_frame (m : Target.Module) (cd : Bool) (k caller callee : Nat)
    (xs : List Wasm.LocalIdx) (j : Wasm.FuncIdx) (a b ps : List BValType)
    (decl : m.functions[k]? = some caller) (fn : m.funcTypes[j.toNat]? = some callee)
    (callerSig : (moduleCtx m cd).funcType? caller = some (a, b))
    (calleeSig : (moduleCtx m cd).funcType? callee = some (ps, b))
    (inputs : a.all isNumVec) (ret : b.all isNumVec)
    (args : xs.mapM (fun i => a[i.toNat]?) = some ps) (F : Silmaril.Wasm.Binary.Core.Forms) :
    checkCode m (moduleCtx m cd) ⟨[], tailBody xs j⟩ k = .ok () ∧
      Silmaril.Wasm.Binary.Core.Expr F (tailBytes xs j) (tailCore xs j) ∧
      (tailBytes xs j).length ≤ 6 * xs.length + 7 := by
  refine ⟨?_, (tail_expr xs j F).2.1, (tail_size xs j).2⟩
  obtain ⟨len, want⟩ := read_types a xs ps inputs args
  rw [code m cd k caller callee xs j a b ps b decl fn callerSig calleeSig inputs want ret len.symm, args]
  simp

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.TailReads
