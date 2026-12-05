module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs

@[expose] public section

/-! # Wax full target: metadata checks, separate from validity

Validity is a property of the payload `Target.Module` alone (`checkModule`). The advisory
code metadata of `Target.Metadata` is checked here, on its own. It covers the
branch-hinting and compilation-hints proposals, keyed by instruction ordinal.
`checkOutput` returns the two verdicts side by side. Changing the metadata never changes
the validity verdict (`Thms`: `checkOutput_validity_metadata`).

The rules (upstream `check_hints` in `src/lib-wasm/validation.ml` of ocsigen/wax `v0.3.0`,
commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`):

* **Branch hint** (`metadata.code.branch_hint`): only on `if`, `br_if` or a `br_on_*`.
* **Instruction frequency** (`metadata.code.instr_freq`): only on a call, a control
  instruction or a branch-hint target. The value is a byte.
* **Call targets** (`metadata.code.call_targets`): only on an indirect call (`call_ref`,
  `call_indirect` or their `return_` forms). The functions must exist, and the percentages
  add up to at most 100.

These checks keep hints **structurally lossless**:

* Bodies in the payload carry no `hinted` nodes. A hint therefore has exactly one home,
  the metadata, and no hint can live in both.
* Every hint names an existing instruction ordinal of its function's body, at most once.
  So `Target.attachHints` places every hint and drops none.
* Every metadata entry names an existing defined function, at most once.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

def branchHintTarget : BInstr → Bool
  | .if .. | .brIf _ | .brOnNull _ | .brOnNonNull _ | .brOnCast .. | .brOnCastFail ..
  | .brOnCastDescEq .. | .brOnCastDescEqFail .. => true
  | _ => false

def freqTarget (i : BInstr) : Bool :=
  branchHintTarget i ||
  match i with
  | .call _ | .callRef _ | .callIndirect .. | .returnCall _ | .returnCallRef _
  | .returnCallIndirect .. | .block .. | .loop .. | .if .. | .tryTable .. | .try .. => true
  | _ => false

def callTargetsTarget : BInstr → Bool
  | .callRef _ | .callIndirect .. | .returnCallRef _ | .returnCallIndirect .. => true
  | _ => false

def isHinted : BInstr → Bool
  | .hinted .. => true
  | _ => false

/-- Check one hint record on the instruction it decorates. -/
def checkHint (nFuncs : Nat) (i : BInstr) (h : Hints Nat) : Except String Unit := do
  if h.branch.isSome && !branchHintTarget i then
    throw "a branch hint may only prefix if, br_if or br_on_*"
  if let some f := h.freq then
    unless freqTarget i do throw "an instruction-frequency hint may only prefix a call or control instruction"
    unless f < 256 do throw "an instruction frequency is one byte"
  if let some ts := h.targets then
    unless callTargetsTarget i do throw "a call-target hint may only prefix an indirect call"
    unless ts.all (·.1 < nFuncs) do throw "a call target names an unknown function"
    unless (ts.map (·.2)).sum ≤ 100 do throw "the call-target frequencies add up to more than 100%"

/-- Check one function's metadata against its hint-free body. -/
def checkCodeMetadata (nFuncs : Nat) (body : List BInstr) (cm : CodeMetadata) :
    Except String Unit := do
  let instrs := preorderList body
  unless (cm.hints.map (·.1)).Nodup do throw "two hints share an instruction ordinal"
  for (n, h) in cm.hints do
    match instrs[n]? with
    | some i => checkHint nFuncs i h
    | none => throw "a hint's instruction ordinal is past the end of the body"

/-- Check the metadata of an output against its payload. -/
def checkMetadata (o : Output) : Except String Unit := do
  let m := o.payload
  unless m.code.all (fun c => (preorderList c.body).all (!isHinted ·)) do
    throw "a payload body carries a hint; hints belong to the metadata"
  unless (o.metadata.code.map (·.1)).Nodup do throw "two metadata entries for one function"
  let nFuncs := m.funcTypes.length
  for (k, cm) in o.metadata.code do
    match m.code[k]? with
    | some c => checkCodeMetadata nFuncs c.body cm
    | none => throw "metadata for an unknown function"

/-- Validity of the payload and well-formedness of the metadata, as two verdicts. -/
structure OutputVerdict where
  validity : ModVerdict
  metadata : Except String Unit

def checkOutput (o : Output) (cd : Bool := true) : OutputVerdict :=
  ⟨checkModule o.payload cd, checkMetadata o⟩

end Silmaril.Wasm.Wax.Full.Validate
