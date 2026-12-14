module

public import Silmaril.Wasm.Execution.ForthFunctions.Packed.Defs
import Silmaril.Proofs.Wasm.Execution.ForthFunctions.Packed.Execution

/-! # Nested execution of packed Forth through a Wasm export -/

public section

namespace Silmaril.Wasm.Execution.ForthFunctions.Packed

open Core SingleThreaded Validation Silmaril.Calculi

variable (o : GrowOracle) (program input : ForthVM.Cell) (tail : List Val)

theorem startup : start? o 1 ⟨{}, ForthVM.module, []⟩ = some instance_ :=
  Proofs.Wasm.Execution.ForthFunctions.Packed.startup o

theorem eval_typed (ts : List Typed.Cell) :
    Nonempty (Forth.Typed.HasType (linked o).signature.spec (linked o).calls evalWord
      (some Ty.i32 :: some Ty.i32 :: ts) (some Ty.i64 :: ts)) :=
  Proofs.Wasm.Execution.ForthFunctions.Packed.eval_typed o ts

/-- Finite-budget outer execution realizes the inner interpreter for every
program and input. The store and suffix are unchanged, even on refusal. -/
theorem eval_iff (r : Answer Nat) :
    Models.computed (linked o) evalWord (inputs program input tail) r ↔
      r = output (ForthVM.spec program input) tail :=
  Proofs.Wasm.Execution.ForthFunctions.Packed.eval_iff o program input tail r

/-- A widened cell corresponds exactly to a capacity-respecting inner Forth
execution with that singleton result. -/
theorem value_iff (x : ForthVM.Cell) :
    Models.computed (linked o) evalWord (inputs program input tail) (output (x.setWidth 64) tail) ↔
      ForthVM.Fits ⟨ForthVM.unpack 8 program, [input], []⟩ ∧
        Forth.Eval ForthVM.machine ⟨ForthVM.unpack 8 program, [input], []⟩ (.ok [x]) :=
  Proofs.Wasm.Execution.ForthFunctions.Packed.value_iff o program input tail x

theorem square :
    Models.computed (linked o) evalWord (inputs 0x61 input tail) (output ((input * input).setWidth 64) tail) :=
  (eval_iff o _ _ _ _).mpr rfl

theorem overflow :
    Models.computed (linked o) evalWord (inputs 0x2211 input tail) (output (-3) tail) :=
  (eval_iff o _ _ _ _).mpr rfl

end Silmaril.Wasm.Execution.ForthFunctions.Packed
