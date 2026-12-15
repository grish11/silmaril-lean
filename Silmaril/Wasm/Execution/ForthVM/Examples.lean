module

import Silmaril.Wasm.Execution.ForthVM.Thms
meta import Silmaril.Wasm.Execution.ForthVM.Instance
meta import Silmaril.Wasm.SingleThreaded.Exec.InvokeRun

/-! Executable checks of the actual Core entry and examples of the adequacy theorem. -/

namespace Silmaril.Wasm.Execution.ForthVM

open Core SingleThreaded

/-- Check that the repo's ordinary Core interpreter stops with the expected
i64 and that the independent Forth specification gives the same answer. -/
private def check (code input : Cell) (expected : Answer) : Bool :=
  match Exec.runInvoke? neverFail 1000 store 0 [.i32 code, .i32 input] with
  | some (_, true, some (.values [v])) => v == .i64 expected && spec code input == expected
  | _ => false

-- Unsigned widening, operand order, modular addition and multiplication.
#guard check 0 (-1) 0xffffffff
#guard check 0x5b 9 6
#guard check 0x53b 9 0xfffffffa
#guard check 0x49 (-1) 0
#guard check 0x61 (-1) 1

-- Six interior skips, then a literal in the highest slot.
#guard check 0xf0000002 99 7

-- First refusal wins. Both nonsingleton final depths are rejected.
#guard check 0x117 0 (-1)
#guard check 0x74 0 (-2)
#guard check 0x7a9 0 (-3)
#guard check 2 0 (-4)
#guard check 1 0 (-4)

-- The same binary squares every input, including values with the high bit set.
example (o : GrowOracle) (x : Cell) :
    ∃ final, Entry.Finishes (profile o) Det.noHost (invoke store 0 [.i32 0x61, .i32 x])
      final (.values [.i64 ((x * x).setWidth 64)]) :=
  (invoke_answer_iff o 0x61 x _).mpr rfl

-- The unbounded stack can recover from depth three. The module still refuses.
example (x : Cell) : Calculi.Forth.Eval machine ⟨unpack 8 0x2211, [x], []⟩ (.ok [x]) :=
  .more rfl (.more rfl (.more rfl (.more rfl (.halt rfl))))

example (o : GrowOracle) (x : Cell) :
    ∃ final, Entry.Finishes (profile o) Det.noHost (invoke store 0 [.i32 0x2211, .i32 x])
      final (.values [.i64 (-3)]) :=
  (invoke_answer_iff o 0x2211 x _).mpr rfl

end Silmaril.Wasm.Execution.ForthVM
