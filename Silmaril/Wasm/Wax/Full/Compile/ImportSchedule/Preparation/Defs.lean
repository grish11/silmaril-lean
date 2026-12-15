module

public import Silmaril.Wasm.Wax.Full.Compile.ImportSchedule.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs

@[expose] public section

/-! # A named import block with unguarded exports

The host belongs to the whole block. Each item carries a possibly different
external name and local binding. The compact lowering emits the inline names
as standalone exports addressed by the binding in the descriptor's namespace.
-/

namespace Silmaril.Wasm.Wax.Full.ImportSchedule.Preparation

open Target

structure Item where
  name : String
  binding : String
  desc : Text.ImportDesc
  names : List String

def Item.single (host : String) (r : Item) : Text.ModuleField :=
  .import_ host r.name (some r.binding) r.desc r.names

def Item.entry (r : Item) : String × Option String × Text.ImportDesc :=
  (r.name, some r.binding, r.desc)

def Item.siblings (r : Item) : List Text.ModuleField :=
  r.names.map fun n => .export n (Resolve.textKind r.desc) (.id r.binding)

def ordinary (host : String) (rs : List Item) : List Text.ModuleField :=
  rs.map (Item.single host)

def compact (host : String) (rs : List Item) : List Text.ModuleField :=
  .importGroup1 host (rs.map Item.entry) :: rs.flatMap Item.siblings

/-- Expected export order from the items and their inline names, using a
separate running index for each kind. No lookups or body checks occur here. -/
def expected (rs : List Item) : List Target.Export :=
  (rs.foldl (fun a r => emit a (Resolve.textKind r.desc) r.names) ([], [])).1

/-- Only exported bindings must resolve uniquely in their own kind's space.
The counters start at the cursor reached before the block. -/
def Bound (env : Resolve.Env) (cs : List (ExternKind × Nat)) : List Item → Prop
  | [] => True
  | r :: rs =>
    let k := Resolve.textKind r.desc
    (r.names ≠ [] → (space env k).resolve "export target" (.id r.binding) =
      .ok (Resolve.count cs k)) ∧ Bound env (Resolve.bump cs k) rs

/-- The name decoders may accept aliases. Starts and guarded exports are
excluded because they emit additional siblings. -/
structure Decoded (remap : String → String) (d : Located ImportDecl) (r : Item) : Prop where
  externalName : Lower.importName d.desc = .ok r.name
  localName : d.desc.id.desc = r.binding
  descriptor : (Lower.importDesc remap d.desc).1 = r.desc
  exports : Lower.exports d.desc.id.desc d.desc.attributes = .ok r.names
  attributes : ∀ a ∈ d.desc.attributes, a.name ≠ "start" ∧ (a.name = "export" → a.guard = none)

end Silmaril.Wasm.Wax.Full.ImportSchedule.Preparation
