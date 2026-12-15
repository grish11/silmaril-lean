module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Defs
public import Silmaril.Wasm.Binary.Core.Instructions
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.MultiFnFrame
import Silmaril.Wasm.Wax.Full.Compile.Binary.CoreGrammar.Thms
import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.MultiFnFrame

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Binary Silmaril.Wasm.Binary

private theorem emitReturn (j : Wasm.FuncIdx) :
    Decode.Emits (instr (.returnCall j.toNat)) (0x12 :: uleb j.toNat) := by
  rw [instr]
  exact emits_bind (emits_byte 0x12) (emits_u32 "function index" j.value.isLt)

private theorem inputSize {α : Type} (d : Nat → Decode.Dec α) (c : Decode.Cursor) :
    (Decode.fuel >>= d).run c = (d (4 * (c.bytes.size - c.pos) + 4)).run c := rfl

theorem return_index (j : Wasm.FuncIdx) (F : Core.Forms) :
    let bs := 0x12 :: uleb j.toNat
    instrBytes (.returnCall j.toNat) = .ok bs ∧ Core.Instr F bs (.returnCall j) ∧
      bs.length ≤ 6 ∧ Decode.ReadsN (Decode.fuel >>= Decode.instr) bs (.returnCall j.toNat) := by
  have u : (uleb j.toNat).length ≤ 5 := UN.length_le (by decide) (Bridge.uleb_U32 j.value.isLt)
  refine ⟨CoreGrammar.instrBytes_of_emits (emitReturn j), .returnCall (Bridge.uleb_U32 j.value.isLt),
    Nat.succ_le_succ u, ?_⟩
  obtain ⟨b, bs, out, _, read⟩ := Decode.rb_instr (.returnCall j.toNat) (by
    simp [Decode.Fits.instr, Wasm.Idx.toNat])
  have eq := Except.ok.inj ((run_of_emits out).symm.trans (run_of_emits (emitReturn j)))
  have same := congrArg (fun s : Out => s.bytes.toList) eq
  change b :: bs = 0x12 :: uleb j.toNat at same
  rw [same] at read
  intro c rest hints pos win
  have len := congrArg List.length win
  simp only [Decode.Cursor.rest, List.length_drop, Array.length_toList, List.length_append] at len
  change c.bytes.size - c.pos = _ at len
  rw [inputSize]
  exact read (4 * (c.bytes.size - c.pos) + 4) (by omega) c rest hints pos win

theorem return_end (j : Wasm.FuncIdx) (F : Core.Forms) :
    let bs := (0x12 :: uleb j.toNat) ++ [0x0B]
    Decode.Emits (expr [.returnCall j.toNat]) bs ∧ Core.Expr F bs [.returnCall j] := by
  have gr := Core.Instrs.cons (return_index j F).2.1 .nil
  rw [List.append_nil] at gr
  refine ⟨?_, .mk gr⟩
  rw [expr, instrs, instrs, bind_pure_unit]
  exact emits_bind (emitReturn j) (emits_byte 0x0B)

theorem return_boundary :
    instrBytes (.returnCall 127) = .ok [0x12, 0x7F] ∧
      instrBytes (.returnCall 128) = .ok [0x12, 0x80, 0x01] := by
  have a := (return_index ⟨127⟩ Core.Forms.all).1
  have b := (return_index ⟨128⟩ Core.Forms.all).1
  change instrBytes (.returnCall 127) = .ok (0x12 :: uleb 127) at a
  change instrBytes (.returnCall 128) = .ok (0x12 :: uleb 128) at b
  rw [a, b]; simp [uleb]

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.MultiFnFrame
