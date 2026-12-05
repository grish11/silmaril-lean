module

public import Silmaril.Wasm.Wax.Full.Compile.Target.Layout.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Target.Join.Defs

@[expose] public section

/-! # Target normalization: the required payload

An `Output` separates the semantic payload (`Module`) from `Metadata` and `Encoding`
(`Target.Module.Defs`). Two cases remain where the payload itself can carry
non-semantic content, and `Module.normalize` removes both:
* names inside the types (field, parameter and type names, the role of upstream's
  annotated arrays), which belong to the `name` section;
* `hinted` wrappers in bodies, which belong to `CodeMetadata.hints`.

`Output.normalized` is the normalized payload. Round trips (Wasm → Wax → Wasm) are compared on
it. `docs/projects/wasm-wax-full-lowering.md` ("Round-trip normalization") records the
measured changes of the reference compiler and which of them the payload absorbs.
-/

namespace Silmaril.Wasm.Wax.Full.Target

def FuncType.eraseNames {ι α : Type} (f : FuncType ι α) : FuncType ι α :=
  { f with params := f.params.map fun (_, t) => (none, t) }

def CompType.eraseNames {ι α : Type} : CompType ι α → CompType ι α
  | .func f => .func f.eraseNames
  | .struct fs => .struct (fs.map fun (_, t) => (none, t))
  | c => c

/-- Drop the names stored inside a recursion group. -/
def RecType.eraseNames (g : BRecType) : BRecType :=
  g.map fun (_, s) => (none, { s with typ := s.typ.eraseNames })

/-- Remove `hinted` wrappers from an expression. -/
def eraseHints (e : List BInstr) : List BInstr := (detachHints e).1

/-- The payload with type-embedded names and instruction hints removed. -/
def Module.normalize (m : Module) : Module :=
  { m with
    types := m.types.map RecType.eraseNames
    tables := m.tables.map fun t => { t with init := t.init.map eraseHints }
    globals := m.globals.map fun g => { g with init := eraseHints g.init }
    code := m.code.map fun c => { c with body := eraseHints c.body } }

/-- The required payload of an output. -/
def Output.normalized (o : Output) : Module := o.payload.normalize

end Silmaril.Wasm.Wax.Full.Target
