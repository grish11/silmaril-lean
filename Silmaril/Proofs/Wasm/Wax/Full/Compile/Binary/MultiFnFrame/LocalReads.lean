module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.LocalReads.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.MultiFnFrame
import Silmaril.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.ReturnCall.Thms
import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.LocalReads

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Binary Silmaril.Wasm.Binary
open Silmaril.Wasm.Wax.Full.Binary.MultiFnFrame LocalReads

private theorem emit (i : Wasm.LocalIdx) : Decode.Emits (instr (.localGet i.toNat)) (chunk i) := by
  rw [instr]
  exact emits_bind (emits_byte 0x20) (emits_u32 "local index" i.value.isLt)

private theorem lengths (xs : List Wasm.LocalIdx) :
    (encoded xs).length = size xs ∧ size xs ≤ 6 * xs.length := by
  induction xs with
  | nil => exact ⟨rfl, by decide⟩
  | cons i xs ih =>
    have u : (uleb i.toNat).length ≤ 5 := UN.length_le (by decide) (Bridge.uleb_U32 i.value.isLt)
    simp only [encoded, chunk, size, List.flatMap_cons, List.length_append, List.length_cons,
      List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem prepend (xs : List Wasm.LocalIdx) (bs : List UInt8) (ts : List Target.BInstr)
    (is : List Wasm.Instr) (F : Core.Forms) (he : Decode.Emits (expr ts) bs) (hg : Core.Expr F bs is)
    (hf : Decode.Fits.instrs ts) :
    Decode.Emits (expr (target xs ++ ts)) (encoded xs ++ bs) ∧
      Core.Expr F (encoded xs ++ bs) (core xs ++ is) ∧ Decode.Fits.instrs (target xs ++ ts) := by
  induction xs with
  | nil => exact ⟨he, hg, hf⟩
  | cons i xs ih =>
    obtain ⟨out, gr, fit⟩ := ih
    change Decode.Emits (expr (.localGet i.toNat :: (target xs ++ ts))) ((chunk i ++ encoded xs) ++ bs) ∧
      Core.Expr F ((chunk i ++ encoded xs) ++ bs) (.localGet i :: (core xs ++ is)) ∧
      Decode.Fits.instrs (.localGet i.toNat :: (target xs ++ ts))
    rw [List.append_assoc]
    refine ⟨?_, ?_, ?_⟩
    · rw [expr, instrs, bind_assoc]
      exact emits_bind (emit i) out
    · generalize encoded xs ++ bs = rest at gr ⊢
      cases gr with
      | mk g =>
        rw [← List.append_assoc]
        exact .mk (.cons (.localGet (Bridge.uleb_U32 i.value.isLt)) g)
    · rw [Decode.Fits.instrs, Decode.Fits.instr]
      exact ⟨i.value.isLt, fit⟩

theorem prefix_expr (xs : List Wasm.LocalIdx) (bs : List UInt8) (ts : List Target.BInstr)
    (is : List Wasm.Instr) (F : Core.Forms) (he : Decode.Emits (expr ts) bs) (hg : Core.Expr F bs is)
    (hf : Decode.Fits.instrs ts) :
    Decode.Emits (expr (target xs ++ ts)) (encoded xs ++ bs) ∧
      Core.Expr F (encoded xs ++ bs) (core xs ++ is) ∧
      Decode.ReadsN Decode.expr (encoded xs ++ bs) (target xs ++ ts) := by
  obtain ⟨out, gr, fits⟩ := prepend xs bs ts is F he hg hf
  obtain ⟨written, enc, read⟩ := Decode.rb_expr _ fits
  have eq := Except.ok.inj ((run_of_emits enc).symm.trans (run_of_emits out))
  have same := congrArg (fun s : Out => s.bytes.toList) eq
  change written = encoded xs ++ bs at same
  exact ⟨out, gr, same ▸ read⟩

private theorem fits_return (j : Wasm.FuncIdx) : Decode.Fits.instrs [.returnCall j.toNat] := by
  simp [Decode.Fits.instrs, Decode.Fits.instr, Wasm.Idx.toNat]

theorem tail_expr (xs : List Wasm.LocalIdx) (j : Wasm.FuncIdx) (F : Core.Forms) :
    Decode.Emits (expr (tailBody xs j)) (tailBytes xs j) ∧ Core.Expr F (tailBytes xs j) (tailCore xs j) ∧
      Decode.ReadsN Decode.expr (tailBytes xs j) (tailBody xs j) := by
  obtain ⟨out, gr⟩ := return_end j F
  exact prefix_expr xs _ _ _ F out gr (fits_return j)

theorem tail_size (xs : List Wasm.LocalIdx) (j : Wasm.FuncIdx) :
    (tailBytes xs j).length = size xs + (uleb j.toNat).length + 2 ∧
      (tailBytes xs j).length ≤ 6 * xs.length + 7 := by
  have h := lengths xs
  have t := (return_index j .all).2.2.1
  simp only [tailBytes, List.length_append, List.length_cons, List.length_nil] at t ⊢
  omega

theorem tail_read (xs : List Wasm.LocalIdx) (j : Wasm.FuncIdx) :
    Decode.exprOf ⟨(tailBytes xs j).toArray⟩ = .ok (tailBody xs j) := by
  obtain ⟨out, gr⟩ := return_end j .all
  obtain ⟨written, _, fits⟩ := prepend xs _ _ _ .all out gr (fits_return j)
  simpa [tailBytes, tailBody] using Decode.exprOf_expr _ fits (written {})

-- Repeated, out-of-order reads straddle the unsigned LEB128 boundary.
private theorem boundary_reads :
    Decode.exprOf ⟨#[0x20, 0x80, 1, 0x20, 0x7F, 0x20, 0x80, 1, 0x12, 0x80, 1, 0x0B]⟩ =
      .ok [.localGet 128, .localGet 127, .localGet 128, .returnCall 128] := by
  have bs : tailBytes [⟨128⟩, ⟨127⟩, ⟨128⟩] ⟨128⟩ =
      [0x20, 0x80, 1, 0x20, 0x7F, 0x20, 0x80, 1, 0x12, 0x80, 1, 0x0B] := by decide +kernel
  have read := tail_read [⟨128⟩, ⟨127⟩, ⟨128⟩] ⟨128⟩
  rw [bs] at read
  exact read

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.LocalReads
