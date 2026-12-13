module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.StructMember.Defs
import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Thms

namespace Silmaril.Proofs.Wasm.Wax.Full.Binary.StructMember

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Binary
open Silmaril.Wasm.Wax.Full.Binary.StructMember

private theorem emits_unique {w : Enc Unit} {xs ys : List UInt8}
    (hx : Decode.Emits w xs) (hy : Decode.Emits w ys) : xs = ys := by
  have eq := (hx {}).symm.trans (hy {})
  simpa using congrArg (fun p : Unit × Out => p.2.bytes.toList) (Except.ok.inj eq)

private theorem reads_remaining {α : Type} {a : α} {bs : List UInt8} {d : Nat → Decode.Dec α}
    (hr : ∀ n, 3 * bs.length < n → Decode.ReadsN (d n) bs a) :
    Decode.ReadsN (do d (← Decode.fuel)) bs a := by
  intro c rest hn hp hb
  have len := congrArg List.length hb
  simp [Decode.Cursor.rest] at len
  change (d (4 * (c.bytes.size - c.pos) + 4)).run c = _
  exact hr _ (by omega) c rest hn hp hb

private theorem readback {a : Target.BInstr} {bs : List UInt8}
    (hf : Decode.Fits.instr a) (he : Decode.Emits (Binary.instr a) bs) : Readback a bs := by
  have fits : Decode.Fits.instrs [a] := by simp [Decode.Fits.instrs, hf]
  have emit : Decode.Emits (Binary.expr [a]) (bs ++ [0x0b]) := by
    intro s
    simp [Binary.expr, instrs, StateT.run_bind, he _, byte, bytes]
  refine ⟨he, ?_, emit, ?_, ?_⟩
  · obtain ⟨b, tail, hw, _, hr⟩ := Decode.rb_instr a hf
    rw [emits_unique hw he] at hr
    exact reads_remaining hr
  · obtain ⟨xs, hw, hr⟩ := Decode.rb_expr [a] fits
    rwa [emits_unique hw emit] at hr
  · simpa using Decode.exprOf_expr [a] fits (emit {})

public theorem get (s : Option Target.Signage) (i j : Nat) (hi : i < 2 ^ 32) (hj : j < 2 ^ 32) :
    Readback (.structGet s i j) (octets (getOpcode s) i j) := by
  apply readback (by simpa [Decode.Fits.instr] using And.intro hi hj)
  intro out
  simp [-Nat.reducePow, Binary.instr, octets, getOpcode, u32, u32?, hi, hj, bytes,
    StateT.run_bind, Array.append_assoc]
  rfl

public theorem set (i j : Nat) (hi : i < 2 ^ 32) (hj : j < 2 ^ 32) :
    Readback (.structSet i j) (octets 0x05 i j) := by
  apply readback (by simpa [Decode.Fits.instr] using And.intro hi hj)
  intro out
  simp [-Nat.reducePow, Binary.instr, octets, u32, u32?, hi, hj, bytes,
    StateT.run_bind, Array.append_assoc]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Binary.StructMember
