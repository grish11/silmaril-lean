module

public import Silmaril.Wasm.Execution.ForthFunctions.Defs

/-! # Two modules implementing the same Forth dictionary -/

@[expose] public section

namespace Silmaril.Wasm.Execution.ForthFunctions.Examples

open Core SingleThreaded Silmaril.Calculi.Forth

def i32 : ValType := .num (.int .i32)
def i64 : ValType := .num (.int .i64)

/-- Start initializes the global. "pair" reads it, computes an i32, and
returns an i64 followed by the computed i32. "fail" writes before trapping. -/
def library (subtract : Bool) : Wasm.Module where
  types := [⟨[⟨true, [], .func ⟨[], []⟩⟩]⟩,
    ⟨[⟨true, [], .func ⟨[i32, i64], [i64, i32]⟩⟩]⟩,
    ⟨[⟨true, [], .func ⟨[i32], []⟩⟩]⟩]
  tags := [⟨0⟩]
  globals := [⟨⟨.var, i32⟩, [.intConst .i32 0]⟩]
  funcs := [
    ⟨⟨0⟩, [], [.intConst .i32 3, .globalSet ⟨0⟩]⟩,
    ⟨⟨1⟩, [], [.localGet ⟨1⟩, .localGet ⟨0⟩, .globalGet ⟨0⟩,
      .intBinOp .i32 (if subtract then .sub else .add)]⟩,
    ⟨⟨2⟩, [], [.localGet ⟨0⟩, .globalSet ⟨0⟩, .unreachable]⟩,
    ⟨⟨0⟩, [], [.throw ⟨0⟩]⟩,
    ⟨⟨2⟩, [], [.localGet ⟨0⟩, .globalSet ⟨0⟩]⟩]
  start := some ⟨0⟩
  exports := [⟨"pair", .func ⟨1⟩⟩, ⟨"fail", .func ⟨2⟩⟩, ⟨"raise", .func ⟨3⟩⟩, ⟨"set", .func ⟨4⟩⟩]

abbrev Program := Code Val String String

def rules : Rules String where
  dict name := if name == "calculate" then some [.lit (.i32 10), .lit (.i64 20), .prim "pair"] else none
  test v := v != .i32 0

def input (subtract : Bool) : Entry.ModuleInput Empty := ⟨{}, library subtract, []⟩

/-- Observe the top-first stack, mutable global, and both failure channels. -/
def probe (subtract : Bool) (ws : Program) (fuel : Nat := 100) :
    Option (List Val × Val × Option Fault × Option Failure) := do
  let ready ← start? neverFail 100 (input subtract)
  let .inl reply ← run? rules neverFail ready 32 fuel ws [.i64 99] | none
  let (st, fault) := match reply with
    | .ok st => (st, none)
    | .error e st => (st, some e)
  let a ← ready.instance_.globals[0]?
  let g ← st.world.store.globals[a]?
  return (st.stack, g.value, fault, st.world.failure)

/-- Names in this dictionary come directly from the supplied module. -/
def direct (subtract : Bool) : Option (List Val) := do
  let ready ← start? neverFail 100 (input subtract)
  let .inl (.ok st) ← run? (exportRules ready.instance_ rules.test) neverFail ready 8 100
    [.call "pair"] [.i64 20, .i32 10] | none
  return st.stack

theorem directCall : direct false = some [.i32 13, .i64 20] := by decide +kernel

theorem addition : probe false [.call "calculate"] =
    some ([.i32 13, .i64 20, .i64 99], .i32 3, none, none) := by decide +kernel

theorem subtraction : probe true [.call "calculate"] =
    some ([.i32 7, .i64 20, .i64 99], .i32 3, none, none) := by decide +kernel

theorem threaded : probe false [.lit (.i32 5), .prim "set", .call "calculate"] =
    some ([.i32 15, .i64 20, .i64 99], .i32 5, none, none) := by decide +kernel

theorem trap : probe false [.lit (.i32 8), .prim "fail", .call "calculate"] =
    some ([.i64 99], .i32 8, some .invalidOperand, some .trap) := by decide +kernel

theorem thrown : probe false [.prim "raise"] =
    some ([.i64 99], .i32 3, some .invalidOperand, some (.thrown 0)) := by decide +kernel

theorem underflow : probe false [.prim "pair"] =
    some ([.i64 99], .i32 3, some .underflow, none) := by decide +kernel

theorem wrongType : probe false [.prim "set"] =
    some ([.i64 99], .i32 3, some .invalidOperand, none) := by decide +kernel

theorem missing : probe false [.prim "absent"] =
    some ([.i64 99], .i32 3, some .unknown, none) := by decide +kernel

theorem shortInvoke : (probe false [.call "calculate"] 0).isNone = true := by decide +kernel

theorem shortStart : (start? neverFail 0 (input false)).isNone = true := by decide +kernel

theorem throwingStart :
    (start? neverFail 100 {input false with module_ := {library false with start := some ⟨3⟩}}).isNone = true :=
  by decide +kernel

theorem illTypedStart :
    (start? neverFail 100 {input false with module_ := {library false with start := some ⟨1⟩}}).isNone = true :=
  by decide +kernel

end Silmaril.Wasm.Execution.ForthFunctions.Examples
