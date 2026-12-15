module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.FamilyDefs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.CallThms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Context
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Core
import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncExports.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.NumSig.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.ETrees.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Input.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Many

open Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full Decompile Decompile.Param NumericBody

theorem traverse {α β : Type} {M : Type → Type} [Monad M] [LawfulMonad M]
    {f : α → M β} {g : α → β} {xs : List α} (h : ∀ x ∈ xs, f x = pure (g x)) :
    xs.mapM f = pure (xs.map g) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

variable (fs : Family)

private theorem funcs : fs.context.funcs = fs.sigs.map sigDef := by
  simp [Family.context, moduleCtx, moduleCtx', CExternType.funcs]

theorem agrees (a : Member) : CallAgreement a.frame fs.table (fs.entry a) := by
  apply CallAgreement.entryAt
  simp [funcs, Family.sigs, Family.table, Member.sig, Function.comp_def]

private theorem types : defaultCheckers.types? {} fs.core.types = some (fs.sigs.map sigDef) :=
  types_sigs fs.sigs

private theorem idx {x i} (hl : fs.length ≤ 2 ^ 32) (hi : (x, i) ∈ fs.zipIdx) :
    (⟨Convert.idx i⟩ : Wasm.TypeIdx).toNat = i := by
  have := List.mem_zipIdx hi
  exact Nat.mod_eq_of_lt (by omega)

private theorem select {x i} (hl : fs.length ≤ 2 ^ 32) (hi : (x, i) ∈ fs.zipIdx) :
    fs.context.type? ⟨Convert.idx i⟩ = some (sigDef x.2.sig) := by
  change (fs.sigs.map sigDef)[(⟨Convert.idx i⟩ : Wasm.TypeIdx).toNat]? = _
  rw [idx fs hl hi, Family.sigs, List.getElem?_map, List.getElem?_map,
    List.mem_zipIdx_iff_getElem?.mp hi]
  rfl

private theorem sigs : fs.sigs.map sigDef = fs.zipIdx.map (fun x => sigDef x.1.2.sig) := by
  apply List.ext_getElem (by simp [Family.sigs])
  intros; simp [Family.sigs]

private theorem assigned (hl : fs.length ≤ 2 ^ 32) :
    fs.core.funcs.mapM (fun f => ({ types := fs.sigs.map sigDef } : Context).type? f.type) =
      some (fs.sigs.map sigDef) := by
  conv_rhs => rw [sigs fs]
  simp only [Family.core, List.mapM_map]
  apply traverse
  rintro ⟨x, i⟩ hi
  exact select fs hl hi

private theorem context (hl : fs.length ≤ 2 ^ 32) :
    Stack.moduleContext? fs.core = some fs.context := by
  unfold Stack.moduleContext?
  simp only [types, Option.bind_eq_bind, Option.bind_some, show fs.core.imports = [] from rfl,
    List.mapM_nil, Option.pure_def, assigned fs hl, show fs.core.tags = [] from rfl,
    show fs.core.tables = [] from rfl, show fs.core.elems = [] from rfl, List.map_nil]
  with_unfolding_all rfl

private theorem state {x i} (hl : fs.length ≤ 2 ^ 32) (hi : (x, i) ∈ fs.zipIdx) :
    Stack.funcState? fs.context (x.2.func i) = some ⟨fs.entry x.2, [], false⟩ :=
  funcStateAtSlot _ _ (select fs hl hi)

theorem readFunc_iff (hl : fs.length ≤ 2 ^ 32) {x i} (hi : fs[i]? = some x) (xs ws) :
    readFunc fs.core i = some (xs, ws) ↔ Body (fs.entry x.2) (.int x.2.frame.result) xs ws ∧
      Fold.flattenList xs = Fold.flattenList x.2.terms := by
  have hf : fs.core.funcs[i]? = some (x.2.func i) := by simp [Family.core, hi]
  simp only [readFunc, hf, context fs hl, state fs hl (List.mem_zipIdx_iff_getElem?.mpr hi),
    Option.bind_eq_bind, Option.bind_some]
  exact read_iff

private theorem pairs {α β γ : Type} (p : β → γ → Bool) (f : α → β) (g : α → γ) (xs : List α)
    (h : ∀ x ∈ xs, p (f x) (g x) = true) : allPairs p (xs.map f) (xs.map g) = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [allPairs, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem valid (hl : fs.length ≤ 2 ^ 32) (hn : (fs.map Prod.fst).Nodup) (h : fs.Typed) :
    ModuleValid fs.core := by
  apply validate?_isSome_iff.mp
  have hall : allPairs (defaultCheckers.func fs.context) fs.core.funcs (fs.sigs.map sigDef) = true := by
    rw [sigs]
    apply pairs
    rintro ⟨x, i⟩ hi
    exact checkFunctionSlot (select fs hl hi) (h x (List.fst_mem_of_mem_zipIdx hi))
  obtain ⟨es, he⟩ := Option.isSome_iff_exists.mp
    (FuncExports.checked fs fs.context (by simp [funcs, Family.sigs]) hl)
  let ds := fs.sigs.map sigDef
  have hg : defaultCheckers.globals? (moduleCtx' fs.core ds [] ds) [] = some [] := by
    with_unfolding_all rfl
  have hc : moduleCtx fs.core (moduleCtx' fs.core ds [] ds) [] [] [] [] [] = fs.context := rfl
  unfold ds at hc hg
  unfold validate? checkModule?
  simp only [types, Option.bind_eq_bind, Option.bind_some, show fs.core.imports = [] from rfl,
    List.mapM_nil, Option.pure_def, assigned fs hl, show fs.core.tags = [] from rfl,
    show fs.core.globals = [] from rfl, hg, show fs.core.tables = [] from rfl,
    show fs.core.elems = [] from rfl, List.map_nil, hc, hall, show fs.core.memories = [] from rfl,
    show fs.core.data = [] from rfl, show fs.core.start = none from rfl, List.all_nil,
    Option.all_none, allPairs, Bool.and_true, ↓reduceIte,
    show fs.core.exports = FuncExports.ordered fs from rfl, he, FuncExports.names, hn]
  rfl

theorem names_of_valid (h : ModuleValid fs.core) : (fs.map Prod.fst).Nodup := by
  obtain ⟨_, ok⟩ := h
  have nd : (fs.core.exports.map Wasm.Export.name).Nodup := by cases ok; assumption
  simpa only [Family.core, FuncExports.names] using nd

private theorem fold (hl : fs.length ≤ 2 ^ 32) (h : fs.Typed) :
    Stack.foldModule? fs.core = some (fs.zipIdx.map fun x => x.1.2.terms) := by
  simp only [Stack.foldModule?, context fs hl, Option.bind_eq_bind, Option.bind_some]
  simp only [Family.core, List.mapM_map]
  apply traverse
  rintro ⟨x, i⟩ hi
  simp only [Function.comp_apply, Stack.foldFunc?, state fs hl hi, Option.map_some]
  exact congrArg some (production (h x (List.fst_mem_of_mem_zipIdx hi))).2.1

private theorem definitions : fs.core.typeDefinitions = fs.sigs.map sigSub := by
  simp [Wasm.Module.typeDefinitions, Family.core, List.flatMap_map, sigRec]
  generalize fs.sigs = ss
  induction ss <;> simp_all

private theorem field {x i} (hl : fs.length ≤ 2 ^ 32) (h : fs.Typed) (hi : (x, i) ∈ fs.zipIdx) :
    Convert.funcField fs.core i (x.2.func i) x.2.terms =
      .ok (x.2.frame.fieldAt i i x.1 x.2.stmts) := by
  have ft : Convert.funcTypeOf fs.core ⟨Convert.idx i⟩ =
      .ok ⟨x.2.sig.1.map Wasm.ValType.num, [.num x.2.sig.2]⟩ := by
    unfold Convert.funcTypeOf
    rw [definitions, idx fs hl hi, List.getElem?_map, Family.sigs, List.getElem?_map,
      List.mem_zipIdx_iff_getElem?.mp hi]
    rfl
  have u := convertFieldSlot (h x (List.fst_mem_of_mem_zipIdx hi)) fs.core x.1 i ⟨Convert.idx i⟩
    ft (FuncExports.attrs fs fs.core rfl hl x i hi) rfl
  rw [idx fs hl hi] at u
  exact u

theorem decompile (hl : fs.length ≤ 2 ^ 32) (hn : (fs.map Prod.fst).Nodup) (h : fs.Typed) :
    Convert.decompile fs.core = .ok fs.ast := by
  obtain ⟨v, hv⟩ := Input.ofModule_ok_iff.mpr (valid fs hl hn h)
  have ex := FuncExports.lowered fs fs.core rfl rfl rfl (by simp [Family.core]) rfl hl
  have tys : fs.core.types.zipIdx.mapM (fun (r, i) => Convert.typeField i r) =
      .ok (fs.zipIdx.map fun (p, i) => sigTypeField i p.2.sig) := by
    simp only [Family.core, Family.sigs, List.zipIdx_map, List.mapM_map]
    apply traverse
    rintro ⟨x, i⟩ _
    exact typeField_sig i x.2.sig
  have zip : (fs.core.funcs.zip (fs.zipIdx.map fun x => x.1.2.terms)).zipIdx =
      fs.zipIdx.map fun x => ((x.1.2.func x.2, x.1.2.terms), x.2) := by
    apply List.ext_getElem (by simp [Family.core])
    intros; simp [Family.core]
  have funs : ((fs.core.funcs.zip (fs.zipIdx.map fun x => x.1.2.terms)).zipIdx.mapM
      fun x => Convert.funcField fs.core (0 + x.2) x.1.1 x.1.2) =
      .ok (fs.zipIdx.map fun (p, i) => p.2.frame.fieldAt i i p.1 p.2.stmts) := by
    rw [zip, List.mapM_map]
    apply traverse
    rintro ⟨x, i⟩ hi
    simp only [Function.comp_apply, Nat.zero_add]
    exact field fs hl h hi
  unfold Convert.decompile
  simp only [hv, fold fs hl h, show fs.core.importedFunctions = [] from rfl,
    show fs.core.imports = [] from rfl, show fs.core.globals = [] from rfl,
    show fs.core.start = none from rfl, List.length_nil, List.filter_nil, ex, beq_self_eq_true,
    tys, show fs.core.memories = [] from rfl, List.zipIdx_nil, bind, Except.bind, pure, Except.pure,
    List.foldlM_nil, List.mapM_nil, funs, List.map_nil, List.append_nil]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Many
