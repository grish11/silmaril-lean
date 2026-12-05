module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Lane.Defs

@[expose] public section

/-! # Interim: lowering direct calls

The counterpart of `Elab.DirectCall`, retired when the calls lane (#7746) is wired. It
lowers `f(args)` to `call $f` and `become f(args)` to `return_call $f`. It recognizes
them by their typed callee: a `get` that leaves no value, which is how `Elab.DirectCall`
records a declared function. A callee that is a value goes to the calls lane as
`call_ref`, so this lane declines it.
-/

namespace Silmaril.Wasm.Wax.Full.Lower.DirectCall

open Target Elab Lower

def lowerLane (h : LowerHooks) (i : TypedInstr) : LowerM (Option (List TInstr)) := do
  let t ← read
  match i.desc with
  | .call ⟨.get x, a, _⟩ args | .tailCall ⟨.get x, a, _⟩ args =>
    if !a.cells.isEmpty then return none
    let tail := match i.desc with | .tailCall .. => true | _ => false
    let code := (← args.mapM h.lowerInstr).flatten
    let fi := index t.info.remap x
    return some (code ++ [if tail then .returnCall fi else .call fi])
  | _ => return none

def lane : LowerLane := ⟨"direct calls (interim)", lowerLane⟩

end Silmaril.Wasm.Wax.Full.Lower.DirectCall
