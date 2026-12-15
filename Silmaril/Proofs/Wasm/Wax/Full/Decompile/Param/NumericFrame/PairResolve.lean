module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Resolve
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.CallDefs

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Two

open Silmaril.Wasm.Wax.Full Decompile Decompile.Param NumericBody

def text (P : Pair) (a b : List Target.TInstr) : Target.Text.Module :=
  { name := none
    fields := [typeT (P.frame .i32) .i32, typeT (P.frame .i64) .i64,
      funcT (P.frame .i32) (P.name .i32) a 0, funcT (P.frame .i64) (P.name .i64) b 1] }

def resolved (P : Pair) (a b : List Target.BInstr) : Target.Module :=
  { types := [groupB (P.frame .i32) .i32, groupB (P.frame .i64) .i64], functions := [0, 1]
    exports := [⟨P.name .i32, .func, 0⟩, ⟨P.name .i64, .func, 1⟩]
    code := [⟨(P.locals .i32).map bval, a⟩, ⟨(P.locals .i64).map bval, b⟩] }

variable (P : Pair)

private theorem explicit (a b) :
    Resolve.explicitTypes (kenv 2) (text P a b).fields =
      .ok ([groupB (P.frame .i32) .i32, groupB (P.frame .i64) .i64],
        known (P.frame .i32), known (P.frame .i32)) := by
  simp only [Resolve.explicitTypes, text, typeT, funcT, List.forIn_cons, List.forIn_nil,
    mapM_one, Resolve.explicitTypes.subType, resolve_sig]
  rfl

private theorem decls (st : Resolve.TypeUses) :
    (Resolve.resolveDecls (renv (P.frame .i32) 2) [useT (P.frame .i32), useT (P.frame .i64)]).run st =
      .ok ([0, 1], st) := by
  have h (t) : (Resolve.typeUse (renv (P.frame .i32) 2) (useT (P.frame t))).run st =
      .ok (tyNum t, st) := use_sig (P.frame t) 2 st
  simp only [StateT.run] at h
  simp only [Resolve.resolveDecls, List.mapM_cons, List.mapM_nil, StateT.run, bind, StateT.bind,
    h, Except.bind]
  rfl

theorem resolve {a b c d} (u : ResolvesBodyC 2 (P.frame .i32).slots.length a c)
    (v : ResolvesBodyC 2 (P.frame .i64).slots.length b d) :
    ∃ o, Resolve.module_ {} (text P a b) = .ok o ∧ o.payload = resolved P c d := by
  have ex : SugarExpand.expandChecked (text P a b) = .ok (text P a b) := by
    simp only [SugarExpand.expandChecked, SugarExpand.check, text, typeT, funcT,
      SugarExpand.check.checkFields, SugarExpand.check.checkField, u.check, v.check,
      SugarExpand.expand, List.map_cons, List.map_nil, SugarExpand.field, u.sugar, v.sugar]
    rfl
  have prep : Resolve.prepared {} (text P a b) = text P a b := by
    simp only [Resolve.prepared, ↓reduceIte, Resolve.declareRefs, text, typeT, funcT,
      List.forIn_cons, List.forIn_nil, Resolve.fieldImports, u.refFuncs, v.refFuncs]
    rfl
  have spaces : Resolve.spaces (text P a b).fields = .ok (kenv 2) := by with_unfolding_all rfl
  unfold Resolve.module_
  simp only [ex, prep, spaces, explicit, bind, Except.bind]
  have hd : Resolve.funcDecls (text P a b).fields = [useT (P.frame .i32), useT (P.frame .i64)] := rfl
  rw [hd]
  simp only [text, typeT, funcT, List.flatMap_cons, List.flatMap_nil, List.nil_append,
    List.mapM_nil, StateT.run_pure]
  simp only [pure, Except.pure]
  erw [decls P]
  let E := renv (P.frame .i32) 2
  have hr := fun st => u.resolve { E with locals := (dSpace (P.frame .i32).slots.length).toArray } [] st rfl rfl
  have hs := fun st => v.resolve { E with locals := (dSpace (P.frame .i64).slots.length).toArray } [] st rfl rfl
  simp only [StateT.run] at hr hs
  simp only [List.filterMap_cons, List.filterMap_nil, List.zipIdx_cons, List.zipIdx_nil,
    List.forIn_cons, List.forIn_nil, useT, sigT, ↓reduceIte, List.replicate_zero, List.nil_append,
    space, local_types, StateT.run, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, Resolve.lift, StateT.lift, pure, Except.pure, bind, Except.bind]
  erw [hr]
  simp only [u.detachHints, u.labelNames]
  cases (Resolve.named (dSpace (P.frame .i32).slots.length).toArray).isEmpty
  all_goals
    simp only [List.isEmpty_nil, Option.isNone_none, Bool.and_self, Bool.false_eq_true, ↓reduceIte,
      StateT.pure, pure, Except.pure]
    simp only [StateT.bind, StateT.get, StateT.lift, pure, Except.pure, bind, Except.bind]
    erw [hs]
    simp only [v.detachHints, v.labelNames]
    cases (Resolve.named (dSpace (P.frame .i64).slots.length).toArray).isEmpty <;> refine ⟨_, rfl, ?_⟩
  all_goals
    change { resolved P c d with types := [Target.RecType.eraseNames (groupB (P.frame .i32) .i32),
      Target.RecType.eraseNames (groupB (P.frame .i64) .i64)] } = _
    rw [erase, erase]; rfl

theorem project {a b c d} (u : Bridge.toCoreInstrs a = .ok c) (v : Bridge.toCoreInstrs b = .ok d) :
    Bridge.toCoreModule (resolved P a b) = .ok (P.core c d, { tableInit := [] }) := by
  simp only [Bridge.toCoreModule, resolved, Bridge.mapRes, proj_type, Bridge.toCoreFuncs,
    proj_locals, u, v, bind, Except.bind]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Two
