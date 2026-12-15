module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.FamilyEnv
import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerPostFunc.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Many

open Silmaril.Wasm.Wax.Full Decompile Decompile.Param

private theorem types (rs : List Row) (tail) (st : Lower.FieldState) (C : Lower.FieldCtx) :
    ∃ prov, Lower.lowerFieldsRec (rs.map Row.typeField ++ tail) st C =
      Lower.lowerFieldsRec tail { st with out := st.out ++ rs.map Row.typeOut, prov } C := by
  induction rs generalizing st with
  | nil => exact ⟨st.prov, by simp⟩
  | cons r rs ih =>
    simp only [List.map_cons, List.cons_append, Lower.lowerFieldsRec, Row.typeField,
      lower_typeSlot r.F _ r.i _ r.ty, ok_bind]
    obtain ⟨v, h⟩ := ih { st with out := st.out ++ [r.typeOut], prov := st.prov ++ [.leaf C.run] }
    exact ⟨v, by simpa [Row.typeOut] using h⟩

theorem globals (rs : List Row) (C : Lower.FieldCtx) :
    ∃ prov, Lower.lowerFields { C with globalsOnly := true } (located rs) { env := C.env0 } =
      .ok { env := C.env0, out := rs.map Row.typeOut, prov } := by
  let D := { C with globalsOnly := true }
  have skip (xs : List Row) (s : Lower.FieldState) :
      Lower.lowerFieldsRec (xs.map Row.fnField) s D = .ok s := by
    induction xs with
    | nil => rfl
    | cons r rs ih =>
      have e : Lower.lowerLocatedRec r.fnField s D = .ok s := by
        simp only [Row.fnField, fnAt, Lower.lowerLocatedRec]
        rw [Lower.lowerField.eq_def]; dsimp only; simp [D]; rfl
      simp only [List.map_cons, Lower.lowerFieldsRec, e, ok_bind, ih]
  obtain ⟨v, h⟩ := types rs (rs.map Row.fnField) { env := C.env0 } D
  rw [skip] at h
  exact ⟨v, h⟩

theorem full (rs ts E code) (eg : E.globals = [])
    (h : ∀ r ∈ rs, Lowers r.F r.L (fields rs ts E) (code r)) :
    ∃ prov, Lower.lowerFields (fields rs ts E) (located rs) { env := E } =
      .ok { env := E, out := (text rs code).fields, prov } := by
  let C := fields rs ts E
  have funcs (xs : List Row) (hx : xs ⊆ rs) (st : Lower.FieldState) (he : st.env = E) :
      ∃ prov, Lower.lowerFieldsRec (xs.map Row.fnField) st C =
        .ok { st with out := st.out ++ xs.map (Row.fnOut code), prov } := by
    induction xs generalizing st with
    | nil => exact ⟨st.prov, by simp [Lower.lowerFieldsRec]; rfl⟩
    | cons r xs ih =>
      have e := lower_fnSlot r.F r.name r.L r.i r.i (code r) r.fn C rfl rfl rfl rfl
        (remap rs ts E) st he eg (h r (hx (by simp)))
      simp only [List.map_cons, Lower.lowerFieldsRec, Row.fnField, e, ok_bind]
      obtain ⟨v, hv⟩ := ih (fun _ hy => hx (List.mem_cons_of_mem _ hy))
        { st with out := st.out ++ [Row.fnOut code r],
                  prov := st.prov ++ [.func C.run (Lower.stmtNodes (fun _ _ => none)
                    (r.L.body.flatMap Conditions.instrItems))] } he
      exact ⟨v, by simpa [Row.fnOut] using hv⟩
  obtain ⟨u, hu⟩ := types rs (rs.map Row.fnField) { env := E } C
  obtain ⟨v, hv⟩ := funcs rs (by simp) { env := E, out := rs.map Row.typeOut, prov := u } rfl
  exact ⟨v, hu.trans hv⟩

private theorem notPrefix (i : Nat) (s : String) (hh : s.toList.head? = some '<') :
    (Convert.typeName i).startsWith s = false := by
  rw [String.startsWith_string_eq_false_iff]
  rintro ⟨xs, e⟩
  have a := congrArg List.head? e
  have ht : (Convert.typeName i).toList.head? = some 't' := by
    simp only [Convert.typeName, String.toList_append]; rfl
  simp [hh, ht] at a

theorem post (rs code) (h : ∀ r ∈ rs, Plain (code r)) (rem) :
    let out := (text rs code).fields
    (out.flatMap fun f => Lower.fieldTypeRefs f ++ (Lower.fieldInstrs f).flatMap Lower.typeRefs).find?
      (·.startsWith "<rec-reuse:") = none ∧
    Lower.synthesizedFields rem [] out true = [] ∧ Lower.reorderGuarded out = out := by
  let out := (text rs code).fields
  have refs : (out.flatMap fun f => Lower.fieldTypeRefs f ++ (Lower.fieldInstrs f).flatMap Lower.typeRefs) =
      rs.map fun r => Convert.typeName r.i := by
    have v (t : Wasm.IntType) : Lower.valRef (tval t) = [] := by cases t <;> rfl
    simp [out, text, Row.typeOut, Row.fnOut, typeT, funcT, useT, sigT, Lower.fieldTypeRefs,
      Lower.fieldTypeRefsRev, Lower.fieldTypeRefsLeaf, Lower.fieldInstrs, Lower.fieldInstrsRev,
      Lower.fieldInstrsLeaf, List.reverseAux_eq, List.flatMap_map, v, binding_refs]
    rw [show rs.flatMap (fun _ => ([] : List String)) = [] by simp, List.nil_append]
    rw [← singles]
    apply List.flatMap_congr
    intro r hr; simp [(h r hr).1]
  have ns (i) : Convert.typeName i ≠ "<string>" := by
    intro e
    have a := notPrefix i "<string>" rfl
    rw [e] at a
    simp at a
  have nr : (out.flatMap fun | .func _ _ _ b _ _ => Lower.refFuncs (Target.preorderList b) | _ => []) = [] := by
    simp [out, text, Row.typeOut, Row.fnOut, typeT, funcT, List.flatMap_map]
    exact fun r hr => (h r hr).2
  change _ ∧ Lower.synthesizedFields rem [] out true = [] ∧ Lower.reorderGuarded out = out
  refine ⟨?_, ?_, reorderGuarded_of_noImportIf _ ?_⟩
  · rw [refs, List.find?_eq_none]
    rintro n hn; obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
    simp only [notPrefix _ "<rec-reuse:" rfl, Bool.false_eq_true, not_false_eq_true]
  · unfold Lower.synthesizedFields
    erw [refs, nr]
    have e : (rs.map fun r => Convert.typeName r.i).filter
        (fun n => n.startsWith "<func:" || n == "<string>") = [] := by
      rw [List.filter_eq_nil_iff]
      rintro n hn; obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
      simp only [notPrefix _ "<func:" rfl, Bool.false_or, beq_iff_eq, ns, not_false_eq_true]
    rw [e]; rfl
  · intro f hf
    simp only [out, text, List.mem_append, List.mem_map] at hf
    rcases hf with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact ⟨rfl, rfl⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Many
