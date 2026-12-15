module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack.Shape
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack.Loops
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack.Check
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack.Fields
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack.Prepare

/-! There are no synthesized signatures or reordered imports. The remap is the identity. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Decompile.StructPair
open Silmaril.Wasm.Wax.Full.Binary.Decode.NumericGroups

open Lower

private abbrev Group := Target.RecType Target.TIdx String

private theorem noRefs (rs : List Group) :
    (rs.map Target.Text.ModuleField.types).flatMap
      (fun f => fieldTypeRefs f ++ (fieldInstrs f).flatMap typeRefs) = [] := by
  simp [List.flatMap_map, fieldTypeRefs, fieldTypeRefsRev, fieldTypeRefsLeaf,
    fieldInstrs, fieldInstrsRev, fieldInstrsLeaf, emptyMap]

private theorem noSynth (rs : List Group) (f : String → String) (sigs : List (String × FuncType))
    (b : Bool) : synthesizedFields f sigs (rs.map .types) b = [] := by
  have ho : HashOrder.foldOrder [] = [] := by with_unfolding_all rfl
  simp only [synthesizedFields, noRefs]
  simp [List.flatMap_map, emptyMap, ho]

private theorem ordered (rs : List Group) : reorderGuarded (rs.map .types) = rs.map .types := by
  have h : flattenGuarded (rs.map .types) [] 0 = (rs.map fun r => ([], .types r), 0) := by
    induction rs with
    | nil => simp [flattenGuarded]
    | cons r rs ih => simp [flattenGuarded, flattenGuardedField, ih]
  simp [reorderGuarded, reorderGuardedNeeded, h, List.foldl_map, isImportField, isDefiningField]

private theorem remap (m : Module Loc) : (Reuse.top m []).remap = id := by
  funext nm
  simp [Reuse.top, Reuse.remap]

public theorem lowered {xs : List Row} {pre post : List Signature}
    {rs : List (Target.RecType Target.TIdx String)}
    (hn : xs.map norm = groups pre post)
    (ht : (groups pre post).mapM (recType id) = .ok rs) :
    lowerModule (xs.map row) = .ok { fields := rs.map .types } := by
  have hc := clean_rows hn
  have hd : declaresCustomDescriptors (xs.map row) = false := by
    simp [declaresCustomDescriptors, row]
  have hf : Check.checkFeatures (xs.map row) false false false = .ok () := by
    simp [Check.checkFeatures, descriptors xs hc]; rfl
  have hi : DeclaredFeatures.declares (xs.map row) "compact-import-section" = false := by
    simp [DeclaredFeatures.declares, row]
  have hsig : Reuse.sigsOf (xs.map row) = [] := by
    simp [Reuse.sigsOf, List.flatMap_map, row, emptyMap]
  have hfeat : featureAnnotations (xs.map row) = .ok [] := by
    simp [featureAnnotations, List.flatMap_map, row, Function.comp_def, emptyMap]; rfl
  obtain ⟨t, e, he⟩ := env xs
  rw [← hn] at ht
  simp only [lowerModule, lowerModuleProv, lowerModuleAll, splices xs hc, okBind, checked hn,
    flat, he, customDescriptorsOn, hd, List.reverse_nil, List.find?_nil, Option.map_none,
    Option.getD_none, Bool.false_or, show (none == some false) = false from rfl, hf,
    DeclaredFeatures.checkCompactImports, DeclaredFeatures.compactImportsOn, hi,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind, hsig]
  rw [pass xs rs _ _ ht, okBind, pass xs rs _ _ ht, okBind]
  · simp only [List.nil_append, noRefs, List.find?_nil, noSynth, List.append_nil, hfeat, okBind,
      ordered]
    rfl
  all_goals exact remap (xs.map row)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack
