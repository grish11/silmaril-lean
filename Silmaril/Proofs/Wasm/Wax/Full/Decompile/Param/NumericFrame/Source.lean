module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.CallThms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.FamilyDefs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Context
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericSource.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.CExprKTrees.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsRoundTrip.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param NumericBody
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.CExprKTrees
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse

private theorem int_full (t : Wasm.IntType) :
    (intSpelling t).full = Convert.numType (.int t) := by cases t <;> rfl

theorem type_fieldSlot (F : Frame) (t : Wasm.IntType) (j : Nat)
    (hj : IdentOk (Convert.typeName j) ' ' = true) :
    ∃ seg text, FieldRT seg text ∧ seg.target = sigTypeField j (F.sig t) := by
  let ps : List PItem := (F.params t).map fun u => (none, intSpelling u)
  have hn : NamesOk ps := by simp [NamesOk, ps]
  refine ⟨_, _, fieldRT_typeDeclP _ ps [intSpelling t] hj hn, ?_⟩
  simp [typeDeclPSeg, typeDeclPTarget, funcTypeP, sigTypeField, Frame.sig, ps, pItemLoc,
    Function.comp_def, int_full, Convert.ident, Convert.L, Located.noLoc]

theorem type_field (F : Frame) (t : Wasm.IntType) :
    ∃ seg text, FieldRT seg text ∧ seg.target = sigTypeField (tyNum t) (F.sig t) :=
  type_fieldSlot F t _ (identOk_typeName t).2

private def named (ts : List Wasm.IntType) : List SParam :=
  ts.zipIdx.map fun (t, k) => ⟨Convert.localName k, intSpelling t⟩

private theorem names (ts : List Wasm.IntType) : NamesOk (namedItems (named ts)) := by
  simp [NamesOk, namedItems, named]
  rintro _ _ _ i _ rfl rfl _ hx
  cases hx; exact identOk_localName i

private theorem named_sig (F : Frame) (t : Wasm.IntType) :
    funcTypeP (namedItems (named (F.params t))) [intSpelling t] = sigFuncType (F.sig t) := by
  simp only [funcTypeP, namedItems, named, sigFuncType, Frame.sig, List.map_map, Function.comp_def,
    List.map_cons, List.map_nil, int_full, FuncType.mk.injEq, and_true]
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp [pItemLoc, int_full, Convert.L, Convert.ident, Located.noLoc]

private theorem decls (np : Nat) (ls : List Wasm.IntType) :
    (List.range ls.length).map (fun j => (DStmt.decl (np + j)).wax (ls.getD j .i32)) =
      declsOf np (ls.map Wasm.NumType.int) := by
  unfold declsOf
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  have h : i < ls.length := by simpa using h₁
  simp [DStmt.wax, h]

theorem function_fieldSlot {F : Frame} {fs C xs ws} (ag : CallAgreement F fs C)
    (j i : Nat) (hj : IdentOk (Convert.typeName j) '(' = true) (name : String) (h : Body C (.int F.result) xs ws) :
    ∃ seg text, FieldRT seg text ∧ seg.target = F.fieldAt j i name ws := by
  obtain ⟨s, ss, he, hs⟩ := declared_source ag.inputs h
    (F.params F.result).length F.locals.length (fun j => F.locals.getD j .i32)
  rw [decls] at he
  obtain ⟨c, z, hc, ec⟩ := named_field name _ _ _ F.result s ss (names (F.params F.result))
    (identOk_funcName i) hj hs
  exact ⟨c, z, hc, by rw [ec, namedTarget, he, named_sig]; rfl⟩

theorem function_field {F : Frame} {fs C xs ws} (ag : CallAgreement F fs C)
    (i : Nat) (name : String) (h : Body C (.int F.result) xs ws) :
    ∃ seg text, FieldRT seg text ∧ seg.target = F.field i name ws :=
  function_fieldSlot ag _ i (identOk_typeName F.result).1 name h

theorem parse {F : Frame} (name : String) {xs ws} (h : Body F.entry (.int F.result) xs ws) :
    ∃ text p, Render.render (F.ast name ws) = .ok text ∧ parseString text = .ok p ∧
      parseBytes text.toUTF8 = .ok p ∧ relocModule Loc.dummy p = F.ast name ws := by
  obtain ⟨a, x, ha, ea⟩ := type_field F .i32
  obtain ⟨b, y, hb, eb⟩ := type_field F .i64
  obtain ⟨c, z, hc, ec⟩ := function_field (agrees F).calls 0 name h
  have ht : [a.target, b.target, c.target] = F.ast name ws := by
    rw [ea, eb, ec]
    rfl
  obtain ⟨text, p, hr, hp, hl⟩ := parseString_render_fields [(a, x), (b, y), (c, z)] (by simp [ha, hb, hc])
  simp only [List.map_cons, List.map_nil, ht] at hr hl
  exact ⟨text, p, hr, hp, hp, hl⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame
