module

public import Silmaril.Wasm.Execution.ForthFunctions.Packed.Defs
import Silmaril.Wasm.Execution.ForthFunctions.Models.Thms
import Silmaril.Wasm.Verify.Kernel.Defs

public section

namespace Silmaril.Proofs.Wasm.Execution.ForthFunctions.Packed

open Silmaril.Wasm Silmaril.Wasm.Execution Silmaril.Wasm.Execution.ForthFunctions
open Silmaril.Wasm.Execution.ForthFunctions.Packed Core SingleThreaded Validation Silmaril.Calculi

variable (o : GrowOracle) (program input : ForthVM.Cell) (tail : List Val)

theorem startup : start? o 1 ⟨{}, ForthVM.module, []⟩ = some instance_ := by kernel_rfl

theorem eval_typed (ts : List Typed.Cell) :
    Nonempty (Forth.Typed.HasType (linked o).signature.spec (linked o).calls evalWord
      (some Ty.i32 :: some Ty.i32 :: ts) (some Ty.i64 :: ts)) := by
  have h : (linked o).calls "eval" = some ⟨[some Ty.i32, some Ty.i32], [some Ty.i64]⟩ := by kernel_rfl
  exact ⟨.cons (.call ⟨_, h, ts, rfl, rfl⟩) .nil⟩

theorem eval_iff (r : Answer Nat) :
    Models.computed (linked o) evalWord (inputs program input tail) r ↔
      r = output (ForthVM.spec program input) tail := by
  rw [← Models.operational_eq_computed]
  have hsig : resolve? ForthVM.modInst ForthVM.store "eval" = some ⟨0, [Ty.i32, Ty.i32], [Ty.i64]⟩ :=
    by kernel_rfl
  let c : Call := ⟨⟨0, [Ty.i32, Ty.i32], [Ty.i64]⟩, [.i32 program, .i32 input], tail⟩
  let st : State Nat := (linked o).initial (inputs program input tail)
  have ha : Admits ForthVM.modInst "eval" st c :=
    ⟨resolve?_iff.mp hsig, rfl, .cons (.num _) (.cons (.num _) .nil)⟩
  have h : spec o ForthVM.modInst "eval" st (output (ForthVM.spec program input) tail) :=
    .invoke (r := .values [.i64 (ForthVM.spec program input)]) ha
      ⟨ForthVM.invoke_steps (profile o) Det.noHost program input, rfl⟩
  have run : Models.operational (linked o) evalWord (inputs program input tail)
      (output (ForthVM.spec program input) tail) :=
    ⟨4, .step (.call (body := [.prim "eval"]) rfl) (.step (.primOk h) (.step .ret (.halt .done)))⟩
  exact ⟨fun hr => exec_unique ForthVM.store_ok hr run, fun eq => eq ▸ run⟩

theorem value_iff (x : ForthVM.Cell) :
    Models.computed (linked o) evalWord (inputs program input tail) (output (x.setWidth 64) tail) ↔
      ForthVM.Fits ⟨ForthVM.unpack 8 program, [input], []⟩ ∧
        Forth.Eval ForthVM.machine ⟨ForthVM.unpack 8 program, [input], []⟩ (.ok [x]) := by
  rw [eval_iff, ← ForthVM.spec_value_iff]
  constructor
  · intro h
    have vals := congrArg (fun r => (finalState r).stack) h.symm
    exact eq_of_heq (NumVal.mk.inj (Val.num.inj (List.cons.inj vals).1)).2
  · intro h
    rw [h]

end Silmaril.Proofs.Wasm.Execution.ForthFunctions.Packed
