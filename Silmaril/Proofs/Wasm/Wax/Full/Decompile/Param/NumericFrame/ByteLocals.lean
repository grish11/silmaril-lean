module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.CanonicalDefs
import Silmaril.Wasm.Wax.Full.Decompile.Param.DEncode.Thms
import Silmaril.Wasm.Binaryen.Exe.EncodeLocalsThms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Wire

open Silmaril.Wasm.Wax.Full.Decompile.Param NumericBody Frame.Wire Wasm.Binaryen.Exe

theorem u32 {n : Nat} (h : n < 2 ^ 32) : encU32 n = .ok (encU n) := by
  rw [encU32, ite_eq_left h]; rfl

theorem small {n : Nat} (h : n < 128) : encU n = [n.toUInt8] := by
  rw [encU, dite_eq_left h]

private def val (t : Wasm.IntType) := Wasm.ValType.num (.int t)

private theorem groups (ls : List Wasm.IntType) :
    groupLocals (ls.map val) = (runs ls).map (fun (n, t) => (n, val t)) := by
  induction ls with
  | nil => rfl
  | cons t ls ih =>
    simp only [List.map_cons, groupLocals, ih, runs]
    cases runs ls with
    | nil => rfl
    | cons p ps =>
      obtain ⟨n, u⟩ := p
      by_cases h : t = u <;> simp [val, h]

private theorem lengths (ls : List Wasm.IntType) :
    (runs ls).length ≤ ls.length ∧ ((runs ls).map Prod.fst).sum = ls.length := by
  induction ls with
  | nil => simp [runs]
  | cons t ls ih =>
    rw [runs]
    cases h : runs ls with
    | nil => simp [h] at ih; simp [← ih]
    | cons p ps =>
      obtain ⟨n, u⟩ := p
      by_cases e : t = u <;> simp [h, e] at * <;> omega

private theorem entries (rs : List (Nat × Wasm.IntType)) (h : (rs.map Prod.fst).sum < 2 ^ 32) :
    encList (fun (p : Nat × Wasm.ValType) => do pure ((← encU32 p.1) ++ (← encValType p.2)))
      (rs.map (fun (n, t) => (n, val t))) =
      .ok (rs.flatMap fun (n, t) => encU n ++ [numTypeByte (.int t)]) := by
  induction rs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨n, u⟩ := p
    simp only [List.map_cons, List.sum_cons] at h
    have hn := u32 (show n < 2 ^ 32 by omega)
    simp only [List.map_cons, encList, List.flatMap_cons, ih (by omega), hn]
    simp [val, encValType_num, bind, Except.bind, pure, Except.pure]

theorem enc_locals (ls : List Wasm.IntType) (h : ls.length < 2 ^ 32) :
    encLocals (ls.map fun t => .num (.int t)) = .ok (locals ls) := by
  change encLocals (ls.map val) = _
  obtain ⟨a, b⟩ := lengths ls
  rw [encLocals, groups, encVec, List.length_map, u32 (by omega), entries _ (by omega)]
  rfl

theorem locals_length (ls : List Wasm.IntType) (h : ls.length < 2 ^ 32) :
    (locals ls).length ≤ 5 + 6 * ls.length := by
  obtain ⟨bs, he, le⟩ := encLocals_nums_ok_length (ls.map Wasm.NumType.int) (by simpa using h)
  simp only [List.map_map, Function.comp_def, enc_locals ls h, Except.ok.injEq] at he
  simpa [he] using le

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Wire
