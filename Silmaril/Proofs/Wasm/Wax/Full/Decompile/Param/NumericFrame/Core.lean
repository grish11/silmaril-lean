module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.CallThms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.FamilyDefs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Context
import Silmaril.Wasm.Wax.Full.Decompile.Param.NumSig.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.ETrees.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Input.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame

open Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param NumericBody

variable {F : Frame} {xs : List Fold.Term} {ws : List (Wasm.Wax.Full.Instr Wasm.Wax.Full.Loc)}

theorem checkFunctionSlot {C : Context} {j : Wasm.TypeIdx} (ht : C.type? j = some (sigDef (F.sig F.result)))
    (h : Body (F.entryAt C) (.int F.result) xs ws) :
    funcCheck tyOkC exprC C ({ F.func (Fold.flattenList xs) with type := j } : Wasm.Func) (sigDef (F.sig F.result)) =
      true := by
  have hd : C.type? ({ F.func (Fold.flattenList xs) with type := j } : Wasm.Func).type = _ := ht
  have hl : localsCheck? tyOkC C ({ F.func (Fold.flattenList xs) with type := j } : Wasm.Func).locals = _ :=
    locals C F.locals
  simp only [funcCheck, hd, ↓reduceIte, expanded, hl, toList_nums,
    Frame.sig, List.map_map, List.map_cons, List.map_nil]
  change exprC (F.entryAt C) (Fold.flattenList xs) [.num (.int F.result)] = true
  have hc := (production h).1 [] (some [.num (.int F.result)]) []
  rw [List.append_nil] at hc
  unfold exprC checkExpr?
  rw [hc]
  cases F.result <;> with_unfolding_all rfl

theorem checkFunction {C : Context} (ht : C.type? (tyIdx F.result) = some (sigDef (F.sig F.result)))
    (h : Body (F.entryAt C) (.int F.result) xs ws) :
    funcCheck tyOkC exprC C (F.func (Fold.flattenList xs)) (sigDef (F.sig F.result)) =
      true :=
  checkFunctionSlot ht h

theorem valid (name : String) (h : Body F.entry (.int F.result) xs ws) :
    ModuleValid (F.core name (Fold.flattenList xs)) := by
  apply validate?_isSome_iff.mp
  let code := Fold.flattenList xs
  let m := F.core name code
  have ht : defaultCheckers.types? {} m.types = some F.context.types := types F name code
  have hm : moduleCtx m (moduleCtx' m F.context.types [] F.context.funcs) [] [] [] [] [] =
      F.context := by with_unfolding_all rfl
  have hf : m.funcs.mapM (fun f => ({ types := F.context.types } : Context).type? f.type) =
      some F.context.funcs := by cases F with | mk ps t ls => cases t <;> rfl
  have hg : defaultCheckers.globals? (moduleCtx' m F.context.types [] F.context.funcs) [] =
      some [] := by with_unfolding_all rfl
  have hall : allPairs (defaultCheckers.func F.context) m.funcs F.context.funcs = true := by
    change (funcCheck tyOkC exprC F.context (F.func _) (sigDef (F.sig F.result)) && true) = true
    rw [checkFunction (typeAt F F.result) h]; rfl
  change (validate? m).isSome
  unfold validate? checkModule?
  simp only [ht, Option.bind_eq_bind, Option.bind_some, show m.imports = [] from rfl,
    List.mapM_nil, Option.pure_def, hf, show m.tags = [] from rfl,
    show m.globals = [] from rfl, hg, show m.tables = [] from rfl, show m.elems = [] from rfl,
    List.map_nil, hm, hall, show m.memories = [] from rfl, show m.data = [] from rfl,
    show m.start = none from rfl, List.all_nil, Option.all_none, allPairs, Bool.and_true,
    ↓reduceIte]
  have hn : (m.exports.map Wasm.Export.name).Nodup := by change [name].Nodup; simp
  simp only [hn, ↓reduceIte]
  with_unfolding_all rfl

private theorem declarations (np : Nat) (ls : List Wasm.IntType) :
    (ls.map (fun t => Wasm.ValType.num (.int t))).zipIdx.mapM (fun (t, j) => do
      pure (Convert.mk (.let_ [(some (Convert.ident (Convert.localName (np + j))),
        some (← Convert.valType t))] none))) = .ok (declsOf np (ls.map Wasm.NumType.int)) := by
  simp only [declsOf, List.zipIdx_map, List.mapM_map, List.map_map, Function.comp_def]
  generalize ls.zipIdx = ts
  induction ts with
  | nil => rfl
  | cons x ts ih =>
    simp only [List.mapM_cons, List.map_cons, ih]
    rfl

theorem convertFieldSlot {C : Context} (h : Body C (.int F.result) xs ws) (m : Wasm.Module)
    (name : String) (i : Nat) (j : Wasm.TypeIdx)
    (ft : Convert.funcTypeOf m j =
      .ok ⟨(F.sig F.result).1.map Wasm.ValType.num, [.num (.int F.result)]⟩)
    (exports : Convert.exportAttrs m (.func ⟨Convert.idx i⟩) = [Convert.stringAttr "export" name])
    (start : Convert.startAttrs m i = []) :
    Convert.funcField m i { F.func (Fold.flattenList xs) with type := j } xs =
      .ok (F.fieldAt j.toNat i name ws) := by
  have named := funcType_named (F.sig F.result)
  have decl := declarations (F.params F.result).length F.locals
  simp only [bind, Except.bind] at decl
  simp only [Frame.sig, List.length_map] at named
  unfold Convert.funcField
  simp only [ft, bind, Except.bind, List.length_map, Frame.sig, named,
    show (F.func (Fold.flattenList xs)).locals = F.locals.map (fun t => Wasm.ValType.num (.int t)) from rfl,
    decl, (production h).2.2, exports,
    start, List.append_nil]
  rfl

theorem convertField {C : Context} (h : Body C (.int F.result) xs ws) (m : Wasm.Module)
    (name : String) (i : Nat)
    (ft : Convert.funcTypeOf m (F.func (Fold.flattenList xs)).type =
      .ok ⟨(F.sig F.result).1.map Wasm.ValType.num, [.num (.int F.result)]⟩)
    (exports : Convert.exportAttrs m (.func ⟨Convert.idx i⟩) = [Convert.stringAttr "export" name])
    (start : Convert.startAttrs m i = []) :
    Convert.funcField m i (F.func (Fold.flattenList xs)) xs = .ok (F.field i name ws) := by
  have hslot := convertFieldSlot h m name i (tyIdx F.result) ft exports start
  cases F with | mk ps t ls => cases t <;> exact hslot

theorem decompile (name : String) (h : Body F.entry (.int F.result) xs ws) :
    Convert.decompile (F.core name (Fold.flattenList xs)) = .ok (F.ast name ws) := by
  let code := Fold.flattenList xs
  let m := F.core name code
  obtain ⟨v, hv⟩ := Input.ofModule_ok_iff.mpr (valid name h)
  change Input.ofModule m = .ok v at hv
  have hc : Stack.moduleContext? m = some F.context := moduleContext F name code
  have fs : m.funcs = [F.func code] := rfl
  have fold : Stack.foldModule? m = some [xs] := by
    simp only [Stack.foldModule?, hc, Option.bind_eq_bind, Option.bind_some, fs,
      List.mapM_cons, Stack.foldFunc?, funcState, Option.map_some, List.mapM_nil]
    change some [Fold.fold _ _ code] = _
    rw [show code = Fold.flattenList xs from rfl, (production h).2.1]
  have ft : Convert.funcTypeOf m (F.func code).type =
      .ok ⟨(F.sig F.result).1.map Wasm.ValType.num, [.num (.int F.result)]⟩ := by
    cases F with | mk ps t ls => cases t <;> with_unfolding_all rfl
  have exports : Convert.exportAttrs m (.func ⟨Convert.idx 0⟩) =
      [Convert.stringAttr "export" name] := by with_unfolding_all rfl
  have field : Convert.funcField m 0 (F.func code) xs = .ok (F.field 0 name ws) :=
    convertField h m name 0 ft exports rfl
  have ex : Convert.loweredExports m 0 0 = m.exports := by with_unfolding_all rfl
  have tys : m.types.zipIdx = [(sigRec (F.sig .i32), 0), (sigRec (F.sig .i64), 1)] := rfl
  have funcs : (m.funcs.zip [xs]).zipIdx = [((F.func code, xs), 0)] := rfl
  change Convert.decompile m = _
  unfold Convert.decompile
  simp only [hv, fold, show m.importedFunctions = [] from rfl, show m.imports = [] from rfl,
    show m.globals = [] from rfl, show m.start = none from rfl, List.length_nil,
    List.filter_nil, ex, beq_self_eq_true, tys, List.mapM_cons, typeField_sig,
    show m.memories = [] from rfl, List.zipIdx_nil, bind, Except.bind, pure, Except.pure,
    List.foldlM_nil, List.mapM_nil, funcs, Nat.zero_add, field]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame
