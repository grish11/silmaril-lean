module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.LocalReads.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.LocalReads

public section

namespace Silmaril.Wasm.Wax.Full.Binary.MultiFnFrame.LocalReads

open Silmaril.Wasm.Binary

/-- Prepend local reads to an expression whose writer, Core grammar and
    decoder bounds are known. Each occurrence contributes its own bytes. -/
theorem prefix_expr (xs : List Wasm.LocalIdx) (bs : List UInt8) (ts : List Target.BInstr)
    (is : List Wasm.Instr) (F : Core.Forms) (he : Decode.Emits (expr ts) bs) (hg : Core.Expr F bs is)
    (hf : Decode.Fits.instrs ts) :
    Decode.Emits (expr (target xs ++ ts)) (encoded xs ++ bs) ∧
      Core.Expr F (encoded xs ++ bs) (core xs ++ is) ∧
      Decode.ReadsN Decode.expr (encoded xs ++ bs) (target xs ++ ts) :=
  Proofs.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.LocalReads.prefix_expr xs bs ts is F he hg hf

/-- Any sequence of local reads followed by a direct tail call and end.
    At an in-bounds, hint-free cursor the reader consumes exactly this
    expression, leaving any suffix. These are codec and grammar laws.
    Scope, operand types and result compatibility require separate validation. -/
theorem tail_expr (xs : List Wasm.LocalIdx) (j : Wasm.FuncIdx) (F : Core.Forms) :
    Decode.Emits (expr (tailBody xs j)) (tailBytes xs j) ∧ Core.Expr F (tailBytes xs j) (tailCore xs j) ∧
      Decode.ReadsN Decode.expr (tailBytes xs j) (tailBody xs j) :=
  Proofs.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.LocalReads.tail_expr xs j F

/-- Exact byte count and a linear upper bound including both the tail opcode and end. -/
theorem tail_size (xs : List Wasm.LocalIdx) (j : Wasm.FuncIdx) :
    (tailBytes xs j).length = size xs + (uleb j.toNat).length + 2 ∧
      (tailBytes xs j).length ≤ 6 * xs.length + 7 :=
  Proofs.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.LocalReads.tail_size xs j

/-- The production whole-expression reader consumes exactly these bytes. -/
theorem tail_read (xs : List Wasm.LocalIdx) (j : Wasm.FuncIdx) :
    Decode.exprOf ⟨(tailBytes xs j).toArray⟩ = .ok (tailBody xs j) :=
  Proofs.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.LocalReads.tail_read xs j

end Silmaril.Wasm.Wax.Full.Binary.MultiFnFrame.LocalReads
