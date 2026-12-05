module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Target.Normalize.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Target.Proposals.Defs

@[expose] public section

/-! # Checked emission: the interface between lowering and the target

The lowering (Wax → `Target.Output`) and decompilation (bytes → Wax) meet at the
target module shape (`Target.Module.Defs`). This module fixes how an output leaves the
compiler. Every output has passed a list of `TargetCheck`s on its payload and carries
the writer's evidence for its bytes, so an invalid module is reported and never emitted
silently.

Checks are pluggable because the validators are separate tracks:
* the full-target validator for the post-3.0 families (T5);
* the certified `Validation.Check.validate?` through the Core bridge (T7). That bridge
  applies to payloads whose `proposals` is `[]`.

The checks available now:
* `structural` checks that indices are in range and that every function has one body.
* `proposals allowed` rejects a payload that uses a proposal that is not enabled. One
  example is the custom-descriptors proposal, which the reference compiler enables only
  with `-X custom-descriptors`.

Neither is validation.
-/

namespace Silmaril.Wasm.Wax.Full

open Target

/-- A named check of a target payload. -/
structure TargetCheck where
  name : String
  check : Module → Except String Unit

/-- In-range indices and one body per function (`Module.indicesInRange`). -/
def TargetCheck.structural : TargetCheck where
  name := "structural"
  check m := if m.indicesInRange then .ok () else .error "an index is out of range"

/-- Every proposal the payload uses is allowed. -/
def TargetCheck.proposals (allowed : Proposal → Bool) : TargetCheck where
  name := "proposals"
  check m :=
    match m.proposals.filter (!allowed ·) with
    | [] => .ok ()
    | ps => .error s!"uses proposals that are not enabled: {repr ps}"

/-- An output that passed its checks, with its binary. -/
structure Emitted where
  output : Output
  wasm : ByteArray
  checks : List String
  wasm_eq : Binary.outputBytes output = .ok wasm

/-- Run the checks on the payload, then write the binary. -/
def emit (checks : List TargetCheck) (o : Output) : Except String Emitted := do
  for c in checks do
    match c.check o.payload with
    | .ok () => pure ()
    | .error e => throw s!"{c.name}: {e}"
  match h : Binary.outputBytes o with
  | .ok w => return ⟨o, w, checks.map (·.name), h⟩
  | .error e => throw e

/-- The binary of the required payload (`Output.normalized`): no metadata, every import
alone. Round-trip outputs are compared on these bytes. -/
def payloadBytes (o : Output) : Except String ByteArray :=
  Binary.moduleBytes o.normalized

end Silmaril.Wasm.Wax.Full
