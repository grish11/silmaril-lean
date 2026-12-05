module

public import Silmaril.Wasm.Wax.Full.Elab.Body.Defs
public import Silmaril.Wasm.Wax.Full.Elab.Control.Defs
public import Silmaril.Wasm.Wax.Full.Elab.Calls.Defs

@[expose] public section

/-! # The registered lanes

The lanes the elaborator uses, in the order they are tried. The integrator owns this
file. A lane implemented in `Elab/<Lane>/Defs.lean` is wired in here with one line,
without editing the dispatcher.
-/

namespace Silmaril.Wasm.Wax.Full.Elab

def lanes : List ElabLane := [Control.lane, Calls.lane]

/-- Elaborate a function body with the registered lanes. -/
def elabFunc (params : List (Option Ident × ValType)) (results : List ValType)
    (body : List (Instr Loc)) (loc : Loc) : ElabM (List TypedInstr) :=
  elabFuncWith lanes params results body loc

end Silmaril.Wasm.Wax.Full.Elab
