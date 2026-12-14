module

public import Silmaril.Wasm.Execution.ForthFunctions.Typed.Defs
import Silmaril.Wasm.Verify.Kernel.Defs

/-! # A fresh Wasm GC reference crossing the Forth stack -/

@[expose] public section

namespace Silmaril.Wasm.Execution.ForthFunctions.Typed.Examples

open Core SingleThreaded Validation Silmaril.Calculi

def boxRef : ValType := .ref ⟨false, .typeIdx ⟨0⟩⟩

def boxes : Wasm.Module where
  types := [⟨[⟨true, [], .struct [⟨.const, .val (.num (.int .i32))⟩]⟩]⟩,
    ⟨[⟨true, [], .func ⟨[.num (.int .i32)], [boxRef]⟩⟩]⟩,
    ⟨[⟨true, [], .func ⟨[boxRef], [.num (.int .i32)]⟩⟩]⟩]
  funcs := [⟨⟨1⟩, [], [.localGet ⟨0⟩, .structNew ⟨0⟩]⟩,
    ⟨⟨2⟩, [], [.localGet ⟨0⟩, .structGet none ⟨0⟩ ⟨0⟩]⟩]
  exports := [⟨"box", .func ⟨0⟩⟩, ⟨"read", .func ⟨1⟩⟩]

def input : Entry.ModuleInput Empty := ⟨{}, boxes, []⟩

def linked : Entry.Ready Empty := (start? neverFail 8 input).get (by decide +kernel)
def rules := exportRules linked.instance_ (fun v => v != .i32 0)
def program : Forth.Code Val String String := [.call "box", .call "read"]

def intShape : List Cell := [some Ty.i32]
def boxShape : List Cell := ((signatures linked "box").get (by decide +kernel)).output

theorem box_type : signatures linked "box" = some ⟨intShape, boxShape⟩ := by kernel_rfl
theorem read_type : signatures linked "read" = some ⟨boxShape, intShape⟩ := by kernel_rfl

def typed (tail : List Cell) : Forth.Typed.HasType (system linked linked.store) (signatures linked)
    program (intShape ++ tail) (intShape ++ tail) :=
  .cons (.call ⟨_, box_type, tail, rfl, rfl⟩) (.cons (.call ⟨_, read_type, tail, rfl, rfl⟩) .nil)

def observe (code : Forth.Code Val String String) (stack : List Val) :
    Option (List Val × Nat × Option Forth.Fault) := do
  let .inl r ← run? rules neverFail linked 16 100 code stack | none
  let st := finalState r
  let fault := match r with | .ok _ => none | .error e _ => some e
  return (st.stack, st.world.store.structs.length, fault)

theorem fresh : observe [.call "box"] [.i32 42] = some ([.ref (.struct 0)], 1, none) := by decide +kernel

theorem roundTrip : observe program [.i32 42] = some ([.i32 42], 1, none) := by decide +kernel

theorem unallocated : observe [.call "read"] [.ref (.struct 0)] =
    some ([.ref (.struct 0)], 0, some .invalidOperand) := by decide +kernel

end Silmaril.Wasm.Execution.ForthFunctions.Typed.Examples
