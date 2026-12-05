module

public import Silmaril.Wasm.Wax.Full.Compile.Target.Layout.Defs

@[expose] public section

/-! # Target normalization: metadata and required payload

Round trips through Wax (Wasm → Wax → Wasm) change emitted output in two kinds of
ways. `docs/projects/wasm-wax-full-lowering.md` ("Round-trip normalization") records the
measured cases. This module states the first kind as functions on `Target.Module`, so
that round-trip statements can be made up to them:

* **Metadata.** It has no effect on validation or execution: the `name` section,
  `target_features`, and the advisory code metadata. That metadata is the
  branch-hinting and compilation-hints proposals' `metadata.code.*` entries, i.e.
  `hinted` wrappers and function compilation priorities. `eraseMetadata` drops all of it.
* **Encoding choices** with the same abstract module. Import grouping (the
  compact-import-section groups) changes bytes but not the flattened import list.
  `ungroupImports` writes every import as a `single`. The element-segment flag byte and
  the signed-writer indices are already a writer choice, not part of `Module`.

The second kind is not handled here: rewrites that change the abstract module while
preserving behaviour. Examples are local reordering, dropped declarative segments, the
`table.get`/`call_ref` ↔ `call_indirect` fusion, and refined cast targets. Each needs its
own semantic argument.
-/

namespace Silmaril.Wasm.Wax.Full.Target

mutual

/-- Remove every `hinted` wrapper. -/
def Instr.eraseHints {R : Spelling} : Instr R → Instr R
  | .hinted _ i => i.eraseHints
  | .block l t b => .block l t (eraseHintsList b)
  | .loop l t b => .loop l t (eraseHintsList b)
  | .if l t a b => .if l t (eraseHintsList a) (eraseHintsList b)
  | .tryTable l t cs b => .tryTable l t cs (eraseHintsList b)
  | .try l t b cs ca => .try l t (eraseHintsList b) (eraseHintsCatches cs) (eraseHintsOpt ca)
  | i => i

def eraseHintsList {R : Spelling} : List (Instr R) → List (Instr R)
  | [] => []
  | i :: is => i.eraseHints :: eraseHintsList is

def eraseHintsCatches {R : Spelling} :
    List (R.Idx × List (Instr R)) → List (R.Idx × List (Instr R))
  | [] => []
  | (t, b) :: cs => (t, eraseHintsList b) :: eraseHintsCatches cs

def eraseHintsOpt {R : Spelling} : Option (List (Instr R)) → Option (List (Instr R))
  | none => none
  | some b => some (eraseHintsList b)

end

/-- Drop names, target features, hints and compilation priorities. -/
def Module.eraseMetadata (m : Module) : Module :=
  { m with
    names := {}
    targetFeatures := []
    code := m.code.map fun c => { c with body := eraseHintsList c.body, priority := none } }

/-- Write every import as a `single`, in the same order. -/
def Module.ungroupImports (m : Module) : Module :=
  { m with imports := m.flatImports.map .single }

/-- The required payload: the module up to metadata and import grouping. Two outputs
with the same payload are the same module for validation and execution. -/
def Module.payload (m : Module) : Module :=
  m.eraseMetadata.ungroupImports

end Silmaril.Wasm.Wax.Full.Target
