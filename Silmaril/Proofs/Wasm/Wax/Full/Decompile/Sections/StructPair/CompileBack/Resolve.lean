module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.StructPair.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Module.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack.Loops

/-! Resolve the entire types-only module using the explicit type table and keep names as metadata. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Binary.Decode.NumericGroups

private abbrev Group := Target.RecType Target.TIdx String

private theorem anonymous (s : Signature) : Target.RecType.eraseNames (single s) = single s := by
  simp [single, Binary.MultiFnFrame.shellRec, Target.RecType.eraseNames, Target.CompType.eraseNames,
    Target.FuncType.eraseNames, Function.comp_def]

private theorem erased (pre post : List Signature) :
    (typesModule pre post).types.map Target.RecType.eraseNames = (typesModule pre post).types := by
  have h (i j : Nat) : Target.RecType.eraseNames (Validate.StructPair.group i j) =
      Validate.StructPair.group i j := by
    simp [Target.RecType.eraseNames, Target.CompType.eraseNames, Validate.StructPair.group,
      Validate.StructPair.member]
  simp [typesModule, Validate.StructPair.types, Function.comp_def, anonymous, h]

private def tm (rs : List Group) : Target.Text.Module := { fields := rs.map .types }

private theorem expand (rs : List Group) : SugarExpand.expandChecked (tm rs) = .ok (tm rs) := by
  have h : SugarExpand.check.checkFields (tm rs).fields = .ok () := by
    induction rs with
    | nil => with_unfolding_all rfl
    | cons r rs ih => exact ih
  simp only [SugarExpand.expandChecked, SugarExpand.check, h, okBind]
  simp [SugarExpand.expand, tm, SugarExpand.field, Function.comp_def]
  rfl

private theorem prepared (rs : List Group) : Resolve.prepared {} (tm rs) = tm rs := by
  unfold Resolve.prepared Resolve.declareRefs
  simp [tm, Resolve.fieldImports]

public theorem resolved (rs : List (Target.RecType Target.TIdx String)) (env : Resolve.Env)
    (pre post : List Signature) (fs es : List (Nat × Target.BFuncType))
    (sp : Resolve.spaces (rs.map .types) = .ok env)
    (ex : Resolve.explicitTypes env (rs.map .types) = .ok ((typesModule pre post).types, fs, es)) :
    ∃ names : Target.Names, names.types = Resolve.named env.types ∧
      Resolve.module_ {} { fields := rs.map .types } =
        .ok { payload := typesModule pre post, metadata := { names } } := by
  have hn {α β : Type} (xs : List α) : xs.filterMap (fun _ => (none : Option β)) = [] := by simp
  have noStart : (tm rs).fields.findSome? (fun | .start f => some f | _ => none) = none := by
    clear sp ex
    induction rs with
    | nil => rfl
    | cons r rs ih => exact ih
  change ∃ names : Target.Names, _ ∧ Resolve.module_ {} (tm rs) = _
  unfold Resolve.module_
  simp only [expand, okBind, prepared]
  erw [noStart]
  simp only [tm, sp, okBind, ex, Resolve.funcDecls, List.flatMap_map, List.filterMap_map,
    Function.comp_def, emptyMap, hn, List.zipIdx_nil, List.forIn_nil, List.mapM_nil, pure_bind,
    List.forIn_map]
  repeat' first | rw [skip rs] <;> try { intros; rfl }
  simp only [pure_bind, List.foldl_map]
  let names : Target.Names :=
    { functions := Resolve.named env.funcs, types := Resolve.named env.types,
      fields := env.fields.map fun (i, t) => (i, Resolve.named t), tags := Resolve.named env.tags,
      globals := Resolve.named env.globals, tables := Resolve.named env.tables,
      memories := Resolve.named env.memories, data := Resolve.named env.datas, elem := Resolve.named env.elems }
  refine ⟨names, rfl, ?_⟩
  simp [Resolve.resolveDecls, Resolve.TypeUses.ofTypes, erased]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack
