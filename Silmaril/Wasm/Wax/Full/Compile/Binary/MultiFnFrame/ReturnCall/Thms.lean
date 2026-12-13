module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Defs
public import Silmaril.Wasm.Binary.Core.Instructions
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.ReturnCall

public section

namespace Silmaril.Wasm.Wax.Full.Binary.MultiFnFrame

open Silmaril.Wasm.Binary

/-- For any bounded function index, the ordinary writer emits the direct tail-call
    opcode and unsigned LEB128 immediate. From any in-bounds, hint-free cursor
    the input-sized reader consumes exactly these bytes, leaving any suffix.
    This instruction-grammar law does not require a target in a module. -/
theorem return_index (j : Wasm.FuncIdx) (F : Core.Forms) :
    let bs := 0x12 :: uleb j.toNat
    instrBytes (.returnCall j.toNat) = .ok bs ∧ Core.Instr F bs (.returnCall j) ∧
      bs.length ≤ 6 ∧ Decode.ReadsN (Decode.fuel >>= Decode.instr) bs (.returnCall j.toNat) :=
  Proofs.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.return_index j F

/-- A terminal direct tail call is followed by the expression end byte. -/
theorem return_end (j : Wasm.FuncIdx) (F : Core.Forms) :
    let bs := (0x12 :: uleb j.toNat) ++ [0x0B]
    Decode.Emits (expr [.returnCall j.toNat]) bs ∧ Core.Expr F bs [.returnCall j] :=
  Proofs.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.return_end j F

/-- The immediate crosses from one byte to two at index 128. -/
theorem return_boundary :
    instrBytes (.returnCall 127) = .ok [0x12, 0x7F] ∧
      instrBytes (.returnCall 128) = .ok [0x12, 0x80, 0x01] :=
  Proofs.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.return_boundary

end Silmaril.Wasm.Wax.Full.Binary.MultiFnFrame
