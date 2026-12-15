module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncExports.Defs
public import Silmaril.Wasm.Validation.Check.ValidateFinal
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFuncExports

public section

/-! Extend the ordered export lemmas to the full Core index space, including
the last representable function index. No encoded vector length is needed. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FuncExports

open Silmaril.Wasm Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param Silmaril.Wasm.Wax.Full.Decompile.Param.FuncExports

variable {α : Type} (fs : List (String × α))

theorem exact_iff : (∀ i < fs.length, (fidx i).toNat = i) ↔ fs.length ≤ 2 ^ 32 := by
  constructor
  · intro h
    by_contra hn
    have e := h (2 ^ 32) (by omega)
    change 2 ^ 32 % (2 ^ 32) = 2 ^ 32 at e
    omega
  · intro h i hi
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le hi h)

private theorem indices (hl : fs.length ≤ 2 ^ 32) : ((ordered fs).map Export.index).Nodup := by
  change ((expOf fs).map Export.index).Nodup
  rw [index_expOf]
  apply List.Nodup.map_on _ List.nodup_range
  intro i hi j hj eq
  simp only [Nat.zero_add, ExternIdx.func.injEq] at eq
  have e : (fidx i).toNat = (fidx j).toNat := congrArg Idx.toNat eq
  rwa [(exact_iff fs).mpr hl i (List.mem_range.mp hi), (exact_iff fs).mpr hl j (List.mem_range.mp hj)] at e

theorem checked (C : Context) (hf : C.funcs.length = fs.length) (hl : fs.length ≤ 2 ^ 32) :
    ((ordered fs).mapM (defaultCheckers.export? C)).isSome := by
  apply mapM_isSome
  intro e he
  obtain ⟨⟨p, i⟩, hi, rfl⟩ := List.mem_map.mp he
  have lt := (List.mem_zipIdx' hi).1
  change (externIdxCheck? C (.func (fidx i))).isSome
  simp [externIdxCheck?, (exact_iff fs).mpr hl i lt, hf, lt]

theorem lowered (m : Module) (hi : m.imports = []) (hg : m.globals = []) (hm : m.memories = [])
    (hf : m.funcs.length = fs.length) (he : m.exports = ordered fs) (hl : fs.length ≤ 2 ^ 32) :
    Convert.loweredExports m 0 0 = m.exports := by
  unfold Convert.loweredExports
  simp only [hi, hg, hm, List.foldl_nil, List.length_nil, List.range_zero, List.map_nil,
    List.nil_append, List.append_nil, hf, he, ← index_expOf fs]
  exact flatMap_filter_self _ (indices fs hl)

theorem attrs (m : Module) (he : m.exports = ordered fs) (hl : fs.length ≤ 2 ^ 32)
    (p : String × α) (i : Nat) (h : (p, i) ∈ fs.zipIdx) :
    Convert.exportAttrs m (.func (fidx i)) = [Convert.stringAttr "export" p.1] := by
  let e : Export := ⟨p.1, .func (fidx i)⟩
  have mem : e ∈ ordered fs := List.mem_map.mpr ⟨(p, i), h, rfl⟩
  unfold Convert.exportAttrs
  rw [he, show ExternIdx.func (fidx i) = e.index from rfl, filter_index_singleton _ _ mem (indices fs hl)]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FuncExports
