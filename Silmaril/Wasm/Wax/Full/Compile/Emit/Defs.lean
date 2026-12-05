module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Target.Normalize.Defs

@[expose] public section

/-! # Checked emission: the interface between lowering and the target

The lowering (Wax → `Target.Module`) and decompilation (bytes → Wax) meet at
`Target.Module`. This module fixes how a module leaves the compiler. Every output has
passed a list of `TargetCheck`s and carries the writer's evidence for its bytes, so an
invalid module is reported and never emitted silently.

Checks are pluggable because the validators are separate tracks:
* the full-target validator for the post-3.0 families (T5);
* the certified `Validation.Check.validate?` through the Core bridge (T7).

`structural` is the check available now. It verifies that the function, tag, export
and start indices are in range and that every function has a body. It is not
validation.
-/

namespace Silmaril.Wasm.Wax.Full

open Target

/-- A named check of a target module. -/
structure TargetCheck where
  name : String
  check : Module → Except String Unit

/-- In-range indices and one body per function (`Module.indicesInRange`). -/
def TargetCheck.structural : TargetCheck where
  name := "structural"
  check m := if m.indicesInRange then .ok () else .error "an index is out of range"

/-- A module that passed its checks, with its binary. -/
structure Emitted where
  module : Module
  wasm : ByteArray
  opts : Binary.Options
  checks : List String
  wasm_eq : Binary.moduleBytes module opts = .ok wasm

/-- Run the checks, then write the binary. -/
def emit (checks : List TargetCheck) (m : Module) (opts : Binary.Options := {}) :
    Except String Emitted := do
  for c in checks do
    match c.check m with
    | .ok () => pure ()
    | .error e => throw s!"{c.name}: {e}"
  match h : Binary.moduleBytes m opts with
  | .ok w => return ⟨m, w, opts, checks.map (·.name), h⟩
  | .error e => throw e

/-- The binary of the required payload (metadata erased, imports ungrouped): the bytes
two round-trip outputs are compared on. -/
def payloadBytes (m : Module) : Except String ByteArray :=
  Binary.moduleBytes m.payload

end Silmaril.Wasm.Wax.Full
