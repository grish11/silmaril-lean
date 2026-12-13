module

public import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Module.Defs
public import Silmaril.Wasm.Wax.Full.Syntax.Defs

@[expose] public section

/-! # Import grouping and export placement in the text resolver

Use these projections on the fields *after* sugar expansion and reference declaration.
Moving exports before reference declaration can change which element segments it adds.
-/

namespace Silmaril.Wasm.Wax.Full.ImportSchedule

open Target

/-- The ordered declarations of one field. Keep the import host, external name,
binding and descriptor. Forget export placement and compact encoding boundaries. -/
def declarations : Text.ModuleField → List Text.ModuleField
  | .import_ host name id d _ => [.import_ host name id d []]
  | .importGroup1 host items => items.map fun (n, id, d) => .import_ host n id d []
  | .importGroup2 host d names => names.map fun n => .import_ host n none d []
  | .export .. => []
  | .func id t ls body _ p => [.func id t ls body [] p]
  | .table id t init _ => [.table id t init []]
  | .memory id l init _ => [.memory id l init []]
  | .global id t init _ => [.global id t init []]
  | .tag id t _ => [.tag id t []]
  | f => [f]

/-- Equality of layouts permits regrouping adjacent imports from the same host
and rescheduling exports. All body and segment contents stay in order. -/
def layout (fs : List Text.ModuleField) : List Text.ModuleField :=
  fs.flatMap declarations

/-- The import stream used by `Resolve.module_` for type interning and for the
initial function, table and memory offsets. -/
def imports (fs : List Text.ModuleField) : List (String × String × Text.ImportDesc) :=
  fs.flatMap fun
    | .import_ host n _ d _ => [(host, n, d)]
    | .importGroup1 host items => items.map fun (n, _, d) => (host, n, d)
    | .importGroup2 host d names => names.map fun n => (host, n, d)
    | _ => []

/-- Expand a WAX import block in declaration order. Only the enclosing import
field's location is forgotten. Keep the located host and every located item. -/
def sourceDeclarations (f : Located (ModuleField Loc)) : List (Located (ModuleField Loc)) :=
  match f.desc with
  | .import_ host d => [⟨.import_ host d, d.loc⟩]
  | .importGroup host ds => ds.map fun d => ⟨.import_ host d, d.loc⟩
  | _ => [f]

def sourceLayout (fs : List (Located (ModuleField Loc))) : List (Located (ModuleField Loc)) :=
  fs.flatMap sourceDeclarations

/-- Use one counter for each external kind. -/
abbrev Cursor := List Target.Export × List (ExternKind × Nat)

def emit (acc : Cursor) (k : ExternKind) (names : List String) : Cursor :=
  (names.foldl (fun es n => es ++ [{ name := n, kind := k, index := Resolve.count acc.2 k }])
    acc.1, Resolve.bump acc.2 k)

def space (env : Resolve.Env) : ExternKind → Resolve.Space
  | .func => env.funcs | .table => env.tables | .memory => env.memories
  | .global => env.globals | .tag => env.tags

/-- Inline exports use the cursor *before* the entity advances it.
Standalone exports address the complete binding environment. -/
def advance (env : Resolve.Env) (acc : Cursor) (f : Text.ModuleField) :
    Except String Cursor := do
  let a := (Resolve.fieldImports f).foldl
    (fun c (_, d, ex) => emit c (Resolve.textKind d) ex) acc
  match f with
  | .func _ _ _ _ ex _ => pure (emit a .func ex)
  | .table _ _ _ ex => pure (emit a .table ex)
  | .memory _ _ _ ex => pure (emit a .memory ex)
  | .global _ _ _ ex => pure (emit a .global ex)
  | .tag _ _ ex => pure (emit a .tag ex)
  | .export n k i =>
    let j ← (space env k).resolve "export target" i
    pure (a.1 ++ [{ name := n, kind := k, index := j }], a.2)
  | _ => pure a

/-- An ordered export witness. Computing it never traverses a function body.
It records resolution, including the resolver's unchecked numeric indices.
It does not certify Wasm validation. -/
def Scheduled (env : Resolve.Env) (fs : List Text.ModuleField) (es : List Target.Export) : Prop :=
  ∃ counts, fs.foldlM (advance env) ([], []) = .ok (es, counts)

end Silmaril.Wasm.Wax.Full.ImportSchedule
