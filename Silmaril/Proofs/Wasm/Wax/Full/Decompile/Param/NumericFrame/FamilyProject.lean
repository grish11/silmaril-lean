module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.FamilyPrepared
public import Silmaril.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.Defs

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Many

open Silmaril.Wasm.Wax.Full Decompile Decompile.Param NumericBody

private theorem sections (rs : List Row) (v : Row → List Target.BInstr)
    (h : ∀ r ∈ rs, r.i < 2 ^ 32 ∧ Bridge.toCoreInstrs (v r) = .ok (Fold.flattenList r.key.1.2.terms)) :
    Bridge.mapRes Bridge.toCoreRec (rs.map Row.group) = .ok (rs.map fun r => sigRec r.key.1.2.sig) ∧
    Bridge.toCoreFuncs (rs.map Row.i) (rs.map (Row.code v)) = .ok (rs.map fun r => r.key.1.2.func r.i) ∧
    Bridge.mapRes Bridge.toCoreExport (rs.map Row.exp) =
      .ok (rs.map fun r => ⟨r.name, .func (fidx r.i)⟩) := by
  induction rs with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons r rs ih =>
    obtain ⟨hi, body⟩ := h r List.mem_cons_self
    obtain ⟨a, b, c⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ix : (Convert.idx r.i : Fin (2 ^ 32)) = ⟨r.i, hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
    simp only [List.map_cons, Bridge.mapRes, Bridge.toCoreFuncs, Row.group, Row.code, Row.exp,
      Bridge.toCoreExport, Bridge.toCoreIdx, hi, ↓reduceDIte, proj_type, proj_locals, body,
      a, b, c, bind, Except.bind]
    rw [← ix]
    exact ⟨rfl, rfl, rfl⟩

theorem project {fs : Family} {rs : List Row} {v} (hk : rs.map Row.key = fs.zipIdx)
    (hl : fs.length ≤ 2 ^ 32)
    (h : ∀ r ∈ rs, Bridge.toCoreInstrs (v r) = .ok (Fold.flattenList r.key.1.2.terms)) :
    Bridge.toCoreModule (resolved rs v) = .ok (fs.core, { tableInit := [] }) := by
  have bound (r : Row) (hr : r ∈ rs) : r.i < 2 ^ 32 := by
    have mem : r.key ∈ fs.zipIdx := hk ▸ List.mem_map_of_mem hr
    have lt := (List.mem_zipIdx' mem).1
    exact lt_of_lt_of_le lt hl
  obtain ⟨a, b, c⟩ := sections rs v (fun r hr => ⟨bound r hr, h r hr⟩)
  simp only [Bridge.toCoreModule, resolved, a, b, c, bind, Except.bind, Family.core,
    FuncExports.ordered, ← hk, Family.sigs]
  rw [← (order hk).2]
  simp only [List.map_map, Function.comp_def]
  rfl

open Binary.MultiFnFrame in
/-- The ordered result has the exact structural profile used by the writer's
multi-function folds. Section sizes and body encodings are separate obligations. -/
theorem shell (rs : List Row) (v) : Shell (resolved rs v) := by
  have num (t) : numVal (bval t) = true := by cases t <;> rfl
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp ht
    refine ⟨(r.F.params r.F.result).map bval, [bval r.F.result], ?_, by simp [num], by simp [num]⟩
    simp [Row.group, groupB, sigB, shellRec, Function.comp_def]
  · simp [resolved, Row.exp]
  · simp [resolved, Row.code, num]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Many
