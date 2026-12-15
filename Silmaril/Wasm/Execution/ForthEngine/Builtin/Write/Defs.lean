module

public import Silmaril.Wasm.Execution.ForthEngine.Step.Defs

/-! # Returning imported i32 results to the private Forth stack -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Write

/-- The first output replaces the deepest input. Slot indices start at zero. -/
def slot (inputs i : Nat) : Step.Term :=
  .bin .add (Step.back Step.sp (BitVec.ofNat 32 inputs)) (.const (BitVec.ofNat 32 i))

/-- Wasm leaves its last result on top. Save that cell in scratch local zero
while computing its address, then store it and continue towards the base.
The stack pointer retains its old value throughout. -/
def emit (inputs : Nat) : Nat → Expr
  | 0 => []
  | i + 1 => [.localSet ⟨0⟩] ++ (Step.Dest.slot .data (slot inputs i)).emit ++
      [.localGet ⟨0⟩, Step.store32] ++ emit inputs i

/-- Write a top-first list above the untouched prefix of depth `base`. -/
def apply (base : Cell) (im : Image) : List Cell → Image
  | [] => im
  | y :: ys => apply base (im.put (.slot .data (base + BitVec.ofNat 32 ys.length)) y) ys

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Write
