module

public import Silmaril.Wasm.Wax.Full.Elab.Body.Defs
public import Silmaril.Wasm.Wax.Full.Elab.Control.Defs
public import Silmaril.Wasm.Wax.Full.Elab.Methods.Defs
public import Silmaril.Wasm.Wax.Full.Elab.Calls.Defs
public import Silmaril.Wasm.Wax.Full.Elab.Handlers.Defs
public import Silmaril.Wasm.Wax.Full.Elab.Memory.Defs
public import Silmaril.Wasm.Wax.Full.Elab.Simd.Defs

@[expose] public section

/-! # The registered lanes

The integrator owns this file. It lists the lanes the elaborator uses, in the order they
are tried, and the reference operations. A lane implemented in
`Elab/<Lane>/Defs.lean` is wired in here with one line, without editing the dispatcher.

Order, as agreed on #7730:
1. control;
2. numeric methods;
3. memory, then SIMD values;
4. gc (array methods before struct-field calls);
5. handlers;
6. calls, last.

The calls lane treats any remaining `recv.m(…)` as a struct-field call, so it must come
after every lane that owns a method. Until a lane is wired, its instructions are
reported with their owner (`laneOf`).
-/

namespace Silmaril.Wasm.Wax.Full.Elab

def config : Config where
  lanes := [Control.lane, Methods.lane, Memory.lane, Simd.lane, Handlers.lane, Calls.lane]

def lanes : List ElabLane := config.lanes

/-- The configuration for one module: the calls lane knows each function's reference
type (`funcRefs`: name, declared or synthesized `<func:f>` type name, exactness), so a
function used as a value can be typed. -/
def configFor (funcRefs : List (String × String × Bool)) : Config :=
  { config with lanes := [Control.lane, Methods.lane, Memory.lane, Simd.lane, Handlers.lane,
      Calls.laneWith funcRefs] }

/-- Elaborate a function body with the registered lanes. -/
def elabFunc (params : List (Option Ident × ValType)) (results : List ValType)
    (body : List (Instr Loc)) (loc : Loc) (label : Option Label := none) : ElabM (List TypedInstr) :=
  elabFuncWith config params results body loc label

end Silmaril.Wasm.Wax.Full.Elab
