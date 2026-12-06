module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs

public section

/-! # Flattening conditionals: the one-pass equations

The structural `flattenConditionals` and `flattenSelected` satisfy the equations that
defined them as one-pass `List.flatMap`s. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Flatten

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lower

theorem flattenConditionals_eq (fs : List (Located (ModuleField Loc))) :
    flattenConditionals fs = fs.flatMap fun f => match f.desc with
      | .conditional _ th el =>
        flattenConditionals th.desc ++ ((el.map (flattenConditionals ·.desc)).getD [])
      | _ => [f] := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨d, l⟩ := f
    rw [flattenConditionals, ih, List.flatMap_cons]
    congr 1
    cases d with
    | conditional c th el =>
      obtain ⟨ts, tl⟩ := th
      rcases el with _ | ⟨es, el⟩ <;>
        simp [flattenConditionalsLocated, flattenConditionalsField, flattenConditionalsBlock,
          flattenConditionalsOptBlock]
    | _ => simp [flattenConditionalsLocated, flattenConditionalsField]

theorem flattenSelected_eq (sel : Selection) (fs : List (Located (ModuleField Loc))) :
    flattenSelected sel fs = fs.flatMap fun f => match f.desc with
      | .conditional _ th el => match sel f.loc with
        | some true => flattenSelected sel th.desc
        | some false => ((el.map (flattenSelected sel ·.desc)).getD [])
        | none => []
      | _ => [f] := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨d, l⟩ := f
    rw [flattenSelected, ih, List.flatMap_cons]
    congr 1
    cases d with
    | conditional c th el =>
      obtain ⟨ts, tl⟩ := th
      rcases h : sel l with _ | (_ | _) <;> rcases el with _ | ⟨es, el⟩ <;>
        simp [flattenSelectedLocated, flattenSelectedField, flattenSelectedBlock,
          flattenSelectedOptBlock, h]
    | _ => simp [flattenSelectedLocated, flattenSelectedField]

theorem flattenConditionals_append (a b : List (Located (ModuleField Loc))) :
    flattenConditionals (a ++ b) = flattenConditionals a ++ flattenConditionals b := by
  induction a with
  | nil => rfl
  | cons f fs ih => rw [List.cons_append, flattenConditionals, flattenConditionals, ih,
      List.append_assoc]

theorem flattenSelected_append (sel : Selection) (a b : List (Located (ModuleField Loc))) :
    flattenSelected sel (a ++ b) = flattenSelected sel a ++ flattenSelected sel b := by
  induction a with
  | nil => rfl
  | cons f fs ih => rw [List.cons_append, flattenSelected, flattenSelected, ih,
      List.append_assoc]

theorem flattenConditionals_of_hasConditionalField {m : Module Loc}
    (h : hasConditionalField m = false) : flattenConditionals m = m := by
  induction m with
  | nil => rfl
  | cons f fs ih =>
    simp only [hasConditionalField, List.any_cons, Bool.or_eq_false_iff] at h
    obtain ⟨d, l⟩ := f
    rw [flattenConditionals, ih h.2]
    cases d <;> simp_all [flattenConditionalsLocated, flattenConditionalsField]

theorem flattenSelected_of_hasConditionalField (sel : Selection) {m : Module Loc}
    (h : hasConditionalField m = false) : flattenSelected sel m = m := by
  induction m with
  | nil => rfl
  | cons f fs ih =>
    simp only [hasConditionalField, List.any_cons, Bool.or_eq_false_iff] at h
    obtain ⟨d, l⟩ := f
    rw [flattenSelected, ih h.2]
    cases d <;> simp_all [flattenSelectedLocated, flattenSelectedField]

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Flatten
