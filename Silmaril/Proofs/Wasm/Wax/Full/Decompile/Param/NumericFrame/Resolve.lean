module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnResolve.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.Names
import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnOutput.NameThms
import Silmaril.Wasm.Wax.Full.Compile.Bridge.Instr.Thms

@[expose] public section

/-! Resolve the two signatures and the single exported function. The local name space concatenates
parameters and declared locals in absolute index order. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param NumericBody

def bindings (ts : List Wasm.IntType) (k : Nat) : List (Option String × Target.TValType) :=
  (ts.zipIdx k).map fun p => (some (Convert.localName p.2), tval p.1)

def sigT (F : Frame) (t : Wasm.IntType) (named : Bool) : Target.TFuncType :=
  ⟨(if named then bindings (F.params t) 0 else
    (F.params t).map fun u => (none, tval u)).toArray, #[tval t]⟩

def typeT (F : Frame) (t : Wasm.IntType) (j := tyNum t) : Target.Text.ModuleField :=
  .types #[(some (Convert.typeName j), ⟨.func (sigT F t false), none, true, none, none⟩)]

def useT (F : Frame) (j := tyNum F.result) : Target.TTypeUse :=
  (some (.id (Convert.typeName j)), some (sigT F F.result true))

def funcT (F : Frame) (name : String) (body : List Target.TInstr) (i : Nat := 0)
    (j := tyNum F.result) : Target.Text.ModuleField :=
  .func (some (Convert.funcName i)) (useT F j) (bindings F.locals (F.params F.result).length)
    body [name] none

def lowered (F : Frame) (name : String) (body : List Target.TInstr) : Target.Text.Module :=
  { name := none, fields := [typeT F .i32, typeT F .i64, funcT F name body] }

def sigB (F : Frame) (t : Wasm.IntType) : Target.BFuncType :=
  ⟨((F.params t).map fun u => (none, bval u)).toArray, #[bval t]⟩

def groupB (F : Frame) (t : Wasm.IntType) : Target.BRecType :=
  #[(none, ⟨.func (sigB F t), none, true, none, none⟩)]

def payload (F : Frame) (name : String) (bb : List Target.BInstr) : Target.Module :=
  { types := [groupB F .i32, groupB F .i64], functions := [tyNum F.result],
    exports := [⟨name, .func, 0⟩], code := [⟨F.locals.map bval, bb⟩] }

private theorem val (env : Resolve.Env) (t : Wasm.IntType) :
    Resolve.valType env (tval t) = .ok (bval t) := by cases t <;> rfl

private theorem params (env : Resolve.Env) (ps : List (Option String × Target.TValType))
    (ts : List Wasm.IntType) (h : ps.map Prod.snd = ts.map tval) :
    (ps.mapM fun p => do pure ((none : Option String), ← Resolve.valType env p.2)) =
      .ok (ts.map fun t => (none, bval t)) := by
  induction ts generalizing ps with
  | nil => simp at h; subst ps; rfl
  | cons t ts ih =>
    cases ps with
    | nil => simp at h
    | cons p ps =>
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [List.mapM_cons, h.1, val, ih ps h.2, List.map_cons]
      rfl

theorem widths (ts : List Wasm.IntType) (k : Nat) :
    (bindings ts k).map Prod.snd = ts.map tval := by
  unfold bindings
  apply List.ext_getElem (by simp)
  intros; simp

theorem resolve_sig (env : Resolve.Env) (F : Frame) (t : Wasm.IntType) (n : Bool) :
    Resolve.funcType env (sigT F t n) = .ok (sigB F t) := by
  unfold Resolve.funcType sigT
  simp only [List.mapM_toArray]
  rw [params env _ (F.params t) (by cases n <;> simp [widths, Function.comp_def])]
  cases t <;> rfl

def known (F : Frame) := [(0, sigB F .i32), (1, sigB F .i64)]

def renv (F : Frame) (nf : Nat := 1) := { kenv nf with funcTypes := known F }

theorem mapM_one {α β : Type} (f : α → Except String β) (x : α) :
    #[x].mapM f = (fun y => #[y]) <$> f x := by
  simp only [List.mapM_toArray, List.mapM_cons, List.mapM_nil]
  cases f x <;> rfl

private theorem explicit (F : Frame) (name body) :
    Resolve.explicitTypes (kenv 1) (lowered F name body).fields =
      .ok ([groupB F .i32, groupB F .i64], known F, known F) := by
  simp only [Resolve.explicitTypes, lowered, typeT, funcT, List.forIn_cons, List.forIn_nil,
    mapM_one, Resolve.explicitTypes.subType, resolve_sig]
  rfl

theorem use_sig (F : Frame) (nf : Nat) (st : Resolve.TypeUses) :
    (Resolve.typeUse (renv F nf) (useT F)).run st = .ok (tyNum F.result, st) := by
  have hi : (renv F nf).types.resolve "type" (.id (Convert.typeName (tyNum F.result))) =
      .ok (tyNum F.result) := by
    cases F.result <;> simp [renv, kenv, Resolve.Space.resolve, tyNum, Convert.typeName,
      Nat.repr_eq_ofList_toDigits, Nat.toDigits_of_lt_base, show Nat.digitChar 0 = '0' from Nat.digitChar_eq_zero.mpr rfl,
      show Nat.digitChar 1 = '1' from Nat.digitChar_eq_one.mpr rfl] <;> rfl
  simp only [Resolve.typeUse, useT, hi, resolve_sig, Resolve.typeUse.liftM, StateT.run,
    StateT.bind, bind, StateT.lift, Except.bind, pure, Except.pure]
  cases F.result <;> simp [renv, known, tyNum] <;> rfl

theorem space (F : Frame) :
    (bindings (F.params F.result) 0).map Prod.fst ++
      (bindings F.locals (F.params F.result).length).map Prod.fst = dSpace F.slots.length := by
  unfold bindings dSpace Frame.slots
  rw [← List.map_append, ← List.map_append, ← Nat.zero_add (F.params F.result).length, ← List.zipIdx_append]
  apply List.ext_getElem (by simp)
  intros; simp

theorem local_types (env : Resolve.Env) (ts : List Wasm.IntType) (k : Nat) :
    ((bindings ts k).mapM fun p => Resolve.valType env p.2) = .ok (ts.map bval) := by
  induction ts generalizing k with
  | nil => rfl
  | cons u ts ih =>
    have e : bindings (u :: ts) k = (some (Convert.localName k), tval u) :: bindings ts (k + 1) := rfl
    rw [e, List.mapM_cons, val, ih]; rfl

private theorem expand {F : Frame} {name body bb} (h : ResolvesBodyC 1 F.slots.length body bb) :
    SugarExpand.expandChecked (lowered F name body) = .ok (lowered F name body) := by
  simp only [SugarExpand.expandChecked, SugarExpand.check, lowered, typeT, funcT,
    SugarExpand.check.checkFields, SugarExpand.check.checkField, h.check,
    SugarExpand.expand, List.map_cons, List.map_nil, SugarExpand.field, h.sugar]
  rfl

private theorem prepare {F : Frame} {name body bb} (h : ResolvesBodyC 1 F.slots.length body bb) :
    Resolve.prepared {} (lowered F name body) = lowered F name body := by
  simp only [Resolve.prepared, ↓reduceIte, Resolve.declareRefs, lowered, typeT, funcT,
    List.forIn_cons, List.forIn_nil, Resolve.fieldImports, h.refFuncs]
  rfl

private theorem spaces (F : Frame) (name body) :
    Resolve.spaces (lowered F name body).fields = .ok (kenv 1) := by with_unfolding_all rfl

private theorem resolve_decls (F : Frame) (st : Resolve.TypeUses) :
    (Resolve.resolveDecls (renv F) [useT F]).run st = .ok ([tyNum F.result], st) := by
  have h := use_sig F 1 st
  simp only [StateT.run] at h
  simp only [Resolve.resolveDecls, List.mapM_cons, List.mapM_nil, StateT.run, bind, StateT.bind, h]
  rfl

theorem erase (F : Frame) (t) : Target.RecType.eraseNames (groupB F t) = groupB F t := by
  simp [Target.RecType.eraseNames, Target.CompType.eraseNames, Target.FuncType.eraseNames,
    groupB, sigB, Function.comp_def]

theorem resolve_named {F : Frame} (name : String) {body bb} (h : ResolvesBodyC 1 F.slots.length body bb) :
    Resolve.module_ {} (lowered F name body) =
      .ok { payload := payload F name bb, metadata := { names := F.generatedNames } } := by
  unfold Resolve.module_
  simp only [expand h, prepare h, spaces, explicit, bind, Except.bind]
  have hd : Resolve.funcDecls (lowered F name body).fields = [useT F] := rfl
  rw [hd]
  simp only [lowered, typeT, funcT, List.flatMap_cons, List.flatMap_nil, List.nil_append,
    List.mapM_nil, StateT.run_pure]
  simp only [pure, Except.pure]
  erw [resolve_decls F]
  have hr := fun st => h.resolve { renv F with locals := (dSpace F.slots.length).toArray } [] st rfl rfl
  simp only [StateT.run] at hr
  simp only [List.filterMap_cons, List.filterMap_nil, List.zipIdx_cons, List.zipIdx_nil,
    List.forIn_cons, List.forIn_nil, useT, sigT, ↓reduceIte, List.replicate_zero, List.nil_append,
    space, local_types, StateT.run, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, Resolve.lift, StateT.lift, pure, Except.pure, bind, Except.bind]
  erw [hr]
  simp only [h.detachHints, h.labelNames]
  simp only [Frame.generatedNames, dSpace, named_range]
  cases ((List.range F.slots.length).map fun k => (k, Convert.localName k)).isEmpty
  all_goals
    have payload_eq : { payload F name bb with types := [Target.RecType.eraseNames (groupB F .i32),
        Target.RecType.eraseNames (groupB F .i64)] } = payload F name bb := by rw [erase, erase]; rfl
    rw [← payload_eq]
    rfl

theorem resolve {F : Frame} (name : String) {body bb} (h : ResolvesBodyC 1 F.slots.length body bb) :
    ∃ out, Resolve.module_ {} (lowered F name body) = .ok out ∧ out.payload = payload F name bb :=
  ⟨_, resolve_named name h, rfl⟩

private theorem bval_target (t : Wasm.IntType) : Bridge.toTargetVal (.num (.int t)) = bval t := by
  cases t <;> rfl

theorem proj_type (F : Frame) (t : Wasm.IntType) :
    Bridge.toCoreRec (groupB F t) = .ok (sigRec (F.sig t)) := by
  apply Bridge.toCoreRec_eq_ok.mpr
  simp [Bridge.toTargetRec, Bridge.mapRes, Bridge.toTargetSub, Bridge.toTargetComp,
    Bridge.toTargetFunc, sigRec, sigSub, Frame.sig, Function.comp_def, bval_target, groupB, sigB]
  rfl

theorem proj_locals (ts : List Wasm.IntType) :
    Bridge.mapRes Bridge.toCoreVal (ts.map bval) = .ok (ts.map (fun t => .num (.int t))) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, Bridge.mapRes, ih]
    cases t <;> rfl

theorem project (F : Frame) (name : String) {bb code} (h : Bridge.toCoreInstrs bb = .ok code) :
    Bridge.toCoreModule (payload F name bb) = .ok (F.core name code, { tableInit := [] }) := by
  simp only [Bridge.toCoreModule, payload, Bridge.mapRes, proj_type, Bridge.toCoreFuncs,
    proj_locals, h, bind, Except.bind]
  unfold Frame.core Frame.func
  cases F.result <;> rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame
