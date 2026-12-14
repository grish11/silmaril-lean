module

public import Silmaril.Wasm.Execution.ForthFunctions.Models.Defs
public import Silmaril.Wasm.Execution.ForthVM.Thms

/-! # Using the packed Forth interpreter as a typed Forth dictionary word -/

@[expose] public section

namespace Silmaril.Wasm.Execution.ForthFunctions.Packed

open Core SingleThreaded Silmaril.Calculi

def instance_ : Entry.Ready Nat := ⟨ForthVM.store, ForthVM.modInst⟩

def linked (o : GrowOracle) : Models.Linked String Nat where
  oracle := o
  ready := instance_
  valid := ForthVM.store_ok
  rules := exportRules instance_.instance_ (fun v => v != .i32 0)
  calls := Typed.signatures instance_
  typed := Typed.exports_typed _

def evalWord : Forth.Code Val String String := [.call "eval"]

/-- The inner program is below its input on the outer stack. -/
def inputs (program input : ForthVM.Cell) (tail : List Val) : List Val :=
  .i32 input :: .i32 program :: tail

/-- Inner refusals are ordinary signed i64 returns, not outer faults. -/
def output (v : ForthVM.Answer) (tail : List Val) : Answer Nat :=
  .ok ⟨.i64 v :: tail, ⟨ForthVM.store, none⟩⟩

end Silmaril.Wasm.Execution.ForthFunctions.Packed
