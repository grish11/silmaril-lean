module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.FamilyCore
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericSource.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Source
import Silmaril.Wasm.Wax.Full.Decompile.Param.CExprKTrees.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Many

open Silmaril.Wasm.Wax.Full Decompile Decompile.Param NumericBody FieldRoundTrip FieldSeqParse
open Silmaril.Wasm.Wax.Full.Lex Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps

/-- The numeric suffix has the same lexer properties as the function name.
No fixed token starts with the type-name prefix. -/
private theorem identifier (i : Nat) (c : Char) (hc : idCont c = false) :
    IdentOk (Convert.typeName i) c = true := by
  have ht : (Convert.typeName i).toList = 't' :: '_' :: (toString i).toList := by
    simp [Convert.typeName, String.toList_append]; rfl
  have hf : (Convert.funcName i).toList = 'f' :: '_' :: (toString i).toList := by
    simp [Convert.funcName, String.toList_append]; rfl
  have pref : fixedTokens.all (fun p => !(p.1.toList.take 2 == ['t', '_'])) = true := by decide
  have nt : (fixedTokens.map (·.1)).contains (Convert.typeName i) = false := by
    simp only [Bool.eq_false_iff, ne_eq, List.contains_iff_mem, List.mem_map]
    rintro ⟨p, hp, e⟩
    have h := List.all_eq_true.mp pref p hp
    simp [e, ht] at h
  have nl : NoLonger ('t' :: '_' :: (toString i).toList) c = true := by
    unfold NoLonger
    rw [List.all_eq_true]
    intro p hp
    have h := List.all_eq_true.mp pref p hp
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    right
    cases he : (('t' :: '_' :: (toString i).toList) ++ [c]).isPrefixOf p.1.toList with
    | false => rfl
    | true =>
      obtain ⟨u, hu⟩ := List.isPrefixOf_iff_prefix.mp he
      simp [← hu] at h
  have hh := CExprKTrees.identOk_funcName i
  simp only [IdentOk, hf, ht, nt, nl, hc, List.all_cons, Bool.and_eq_true] at hh ⊢
  simp [PlainStart] at hh ⊢
  exact ⟨⟨by decide, hh.1.1.1.1.2⟩, hh.1.1.1.2⟩

private theorem segments (xs : Module Loc) (h : ∀ f ∈ xs, ∃ a s, FieldRT a s ∧ a.target = f) :
    ∃ rs : List (FieldSeg × String), (∀ p ∈ rs, FieldRT p.1 p.2) ∧
      rs.map (fun p => p.1.target) = xs := by
  induction xs with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons f xs ih =>
    obtain ⟨a, s, ha, e⟩ := h f (by simp)
    obtain ⟨rs, hr, er⟩ := ih (fun x hx => h x (by simp [hx]))
    exact ⟨(a, s) :: rs, List.forall_mem_cons.mpr ⟨ha, hr⟩, by simp [e, er]⟩

theorem parse (fs : Family) (h : fs.Typed) :
    ∃ s p, Render.render fs.ast = .ok s ∧ parseString s = .ok p ∧
      parseBytes s.toUTF8 = .ok p ∧ relocModule Loc.dummy p = fs.ast := by
  have fields : ∀ f ∈ fs.ast, ∃ a s, FieldRT a s ∧ a.target = f := by
    intro f hf
    simp only [Family.ast, List.mem_append, List.mem_map] at hf
    rcases hf with ⟨⟨x, i⟩, _, rfl⟩ | ⟨⟨x, i⟩, hi, rfl⟩
    · exact type_fieldSlot x.2.frame _ i (identifier i ' ' (by decide))
    · exact function_fieldSlot (agrees fs x.2) i i (identifier i '(' (by decide)) x.1
        (h x (List.fst_mem_of_mem_zipIdx hi))
  obtain ⟨rs, hs, e⟩ := segments fs.ast fields
  rw [← e]
  obtain ⟨s, p, hr, hp, hl⟩ := parseString_render_fields rs hs
  exact ⟨s, p, hr, hp, hp, hl⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Many
