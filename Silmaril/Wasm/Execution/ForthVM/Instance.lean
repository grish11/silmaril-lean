module

public import Silmaril.Wasm.Execution.ForthVM.Defs
public import Silmaril.Wasm.Game.Instantiate.Defs

/-! # The closed interpreter instance -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthVM

open Validation

def entryType : Game.FnType := ⟨[.num (.int .i32), .num (.int .i32)], [.num (.int .i64)]⟩

def workerType : Game.FnType :=
  ⟨[.num (.int .i32), .num (.int .i32), .num (.int .i32), .num (.int .i32)], [.num (.int .i64)]⟩

def defined (ty : Game.FnType) : DefType := .defn (.group (.cons (.sub true .nil ty.toComp) .nil)) 0

def moduleType : CModuleType := ⟨[], [.func (defined entryType)]⟩

def modInst : Core.ModuleInst where
  types := [defined entryType, defined workerType]
  funcs := [0, 1]
  exports := [⟨"eval", .func 0⟩]

def store : Core.Store Nat where
  funcs := [⟨defined entryType, modInst, .wasm entry⟩, ⟨defined workerType, modInst, .wasm worker⟩]

def scalar : Game.ScalarInstance where
  imports := []
  exports := [entryType]
  addrs := [0]
  store := store

end Silmaril.Wasm.Execution.ForthVM
