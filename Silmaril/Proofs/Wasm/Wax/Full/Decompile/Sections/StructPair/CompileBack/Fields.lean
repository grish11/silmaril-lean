module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack.Shape
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack.Loops

/-! Locations do not affect type lowering. Both passes preserve the order of the recursion groups. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Decompile.StructPair
open Silmaril.Wasm.Wax.Full.Binary.Decode.NumericGroups

open Lower

private abbrev Group := Target.RecType Target.TIdx String

private theorem val_reloc (v : ValType) : valType id (relocValType Loc.dummy v) = valType id v := by
  cases v <;> try rfl
  rename_i r
  rcases r with ⟨b, t⟩
  cases t <;> rfl

private theorem storage_reloc (t : StorageType) :
    storageType id (relocStorageType Loc.dummy t) = storageType id t := by
  cases t <;> simp [relocStorageType, storageType, val_reloc]

private theorem sub_reloc (s : SubType) : subType id (relocSubType Loc.dummy s) = subType id s := by
  have ho (x : Option Ident) : (x.map (relocIdent Loc.dummy)).map (index id) =
      x.map (index id) := by cases x <;> rfl
  rcases s with ⟨t, u, f, d, e⟩
  cases t <;> simp [relocSubType, relocCompType, subType, ho, relocFuncType, funcType,
    relocFieldType, fieldType, val_reloc, storage_reloc, Function.comp_def, relocIdent, isSpliceField, index]

private theorem group_reloc (x : Row) : recType id (norm x) = recType id x.1 := by
  simp [norm, recType, relocRecType, List.mapM_map, Function.comp_def, sub_reloc, relocIdent]

private theorem step (x : Row) (st : FieldState) (c : FieldCtx) (r : Group)
    (hm : c.info.remap = id) (ht : recType id (norm x) = .ok r) :
    lowerLocatedRec (row x) st c =
      .ok { st with out := st.out ++ [.types r], prov := st.prov ++ [.leaf c.run] } := by
  rw [group_reloc] at ht
  simp [row, lowerLocatedRec, lowerField, hm, ht, bind, Except.bind, pure, Except.pure]

public theorem pass (xs : List Row) (rs : List (Target.RecType Target.TIdx String))
    (c : FieldCtx) (st : FieldState)
    (ht : (xs.map norm).mapM (recType id) = .ok rs) (hm : c.info.remap = id) :
    lowerFields c (xs.map row) st =
      .ok { st with out := st.out ++ rs.map .types,
                    prov := st.prov ++ List.replicate rs.length (.leaf c.run) } := by
  unfold lowerFields
  induction xs generalizing st rs with
  | nil => cases ht; simp [lowerFieldsRec]; rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.mapM_cons] at ht
    cases h : recType id (norm x) with
    | error _ => rw [h] at ht; cases ht
    | ok r =>
      cases hs : (xs.map norm).mapM (recType id) with
      | error _ => rw [h, hs] at ht; cases ht
      | ok tail =>
        rw [h, hs] at ht
        cases ht
        simp [lowerFieldsRec, step x st c r hm h, okBind, ih tail _ hs, List.replicate_succ]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack
