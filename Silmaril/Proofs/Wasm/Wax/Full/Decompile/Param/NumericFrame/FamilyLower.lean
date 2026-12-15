module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.FamilyPasses
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.FamilyCheck
import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Many

open Silmaril.Wasm.Wax.Full Decompile Decompile.Param

private theorem expand (rs : List Row) : Lower.expandSplices (located rs) = .ok (located rs) := by
  let a := fun (b : List (String × SubType) × Module Loc) (r : Row) =>
    (b.1 ++ [(Convert.typeName r.i, subAt r.F.result r.T)], b.2 ++ [r.typeField])
  let g := fun (b : List (String × SubType) × Module Loc) (r : Row) => (b.1, b.2 ++ [r.fnField])
  have u (xs : List Row) (b) : (xs.foldl a b).2 = b.2 ++ xs.map Row.typeField := by
    induction xs generalizing b <;> simp_all [a]
  have v (xs : List Row) (b) : (xs.foldl g b).2 = b.2 ++ xs.map Row.fnField := by
    induction xs generalizing b <;> simp_all [g]
  unfold Lower.expandSplices located
  dsimp only
  rw [loops rs _ _ a g _ _ (fun _ _ _ => rfl) (fun _ _ _ => rfl)]
  simp only [pure_bind, v, u, List.nil_append]; rfl

theorem lower (rs ts E code) (ord : Ordered rs) (hn : (rs.map Row.name).Nodup)
    (he : Lower.collectEnv (located rs) = .ok (ts, E)) (eg : E.globals = []) (ee : E.elems = [])
    (ed : ts.filterMap (fun (n, st) => st.describes.map fun d => (n, d.desc)) = [])
    (h : ∀ r ∈ rs, Lowers r.F r.L (fields rs ts E) (code r))
    (pl : ∀ r ∈ rs, Plain (code r)) : Lower.lowerModule (located rs) = .ok (text rs code) := by
  let m := located rs
  have cond : Lower.hasConditionalField m = false := by
    simp [Lower.hasConditionalField, m, located, Row.typeField, Row.fnField, tyAt, fnAt]
  have flat : Lower.flattenConditionals m = m := Lower.flattenConditionals_of_hasConditionalField cond
  have dd : Lower.declaresCustomDescriptors m = false := by
    simp [Lower.declaresCustomDescriptors, m, located, Row.typeField, Row.fnField, tyAt, fnAt]
  have dec (n) : Lower.DeclaredFeatures.declares m n = false := by
    simp [Lower.DeclaredFeatures.declares, m, located, Row.typeField, Row.fnField, tyAt, fnAt]
  have on : Lower.customDescriptorsOn m {} = false := by simp [Lower.customDescriptorsOn, dd]
  have feat : Lower.Check.checkFeatures m false false false = .ok () := by
    simp [Lower.Check.checkFeatures, Lower.Check.usesCustomDescriptors, m, located, Row.typeField,
      Row.fnField, tyAt, fnAt, subAt, At.exactFalse (Row.ty _), At.exactFalse (Row.fn _)]; rfl
  have compact : Lower.DeclaredFeatures.checkCompactImports m [] = .ok () := by
    simp [Lower.DeclaredFeatures.checkCompactImports, dec]
  have cop (c) : Lower.DeclaredFeatures.compactImportsOn m c = c := by
    simp [Lower.DeclaredFeatures.compactImportsOn, dec]
  have sig : Lower.Reuse.sigsOf m = [] := by
    simp [Lower.Reuse.sigsOf, m, located, List.flatMap_map, Row.typeField, Row.fnField, tyAt, fnAt]
  have ann : Lower.featureAnnotations m = .ok [] := by
    simp [Lower.featureAnnotations, m, located, List.flatMap_map, Row.typeField, Row.fnField, tyAt, fnAt]
    rw [show rs.flatMap (fun _ => ([] : List Attribute)) = [] by simp]; rfl
  let C := fields rs ts E
  obtain ⟨_, u⟩ := globals rs C
  obtain ⟨_, v⟩ := full rs ts E code eg h
  have ex : Lower.expandSplices m = .ok m := expand rs
  have hc : Lower.Check.checkModule m = .ok () := check rs ord hn
  change Lower.collectEnv m = _ at he
  change Lower.lowerModule m = _
  unfold Lower.lowerModule Lower.lowerModuleProv Lower.lowerModuleAll
  simp only [ex, hc, flat, he, dd, on, ok_bind, pure_bind, Option.map_none, Option.getD_none,
    sig, cop, ee, ed, eg, List.map_nil]
  erw [feat, ok_bind, compact, ok_bind, u, ok_bind]
  simp only [show C.env0.globals = [] from eg]
  erw [v, ok_bind]
  obtain ⟨find, synth, reorder⟩ := post rs code pl C.info.remap
  simp only [cond, Bool.not_false, find]
  erw [synth, List.append_nil, ann, ok_bind, reorder]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Many
