module

public import Silmaril.Wasm.Wax.Full.Compile.Target.Instr.Defs

@[expose] public section

/-! # Wax full lowering: binary module syntax

The module of the binary instance, transcribed from `Ast.Binary` in `src/lib-wasm/ast.mli`
of [ocsigen/wax](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-wasm/ast.mli)
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`): imports, including the
compact-import-section groups and exact function imports (custom descriptors), the
index spaces, code with its per-function compilation priority, the extended `name`
section (module, function, local, label, type, table, memory, global, element, data,
field and tag names) and the `target_features` custom section.

Name maps are association lists; the writer sorts them by index, as upstream's `IntMap`
bindings are, and rejects a map that binds an index twice.
-/

namespace Silmaril.Wasm.Wax.Full.Target

/-- `exportable`: the external kinds. -/
inductive ExternKind where
  | func | table | memory | global | tag
  deriving Repr, DecidableEq, Inhabited

/-- `importdesc` of the binary instance. `exact` is the custom-descriptors exact
function import. -/
inductive ImportDesc where
  | func (exact : Bool) (type : Nat)
  | table (t : TableType Nat)
  | memory (l : Limits)
  | global (t : BGlobalType)
  | tag (type : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- `import`. -/
structure Import where
  module : String
  name : String
  desc : ImportDesc
  deriving Repr, DecidableEq, Inhabited

/-- `import_entry`: a plain import or a compact-import-section group (one module name;
`group2` also shares one description). -/
inductive ImportEntry where
  | single (i : Import)
  | group1 (module : String) (items : List (String × ImportDesc))
  | group2 (module : String) (desc : ImportDesc) (names : List String)
  deriving Repr, DecidableEq, Inhabited

/-- `table`: a table type and an optional initializer expression. -/
structure Table where
  type : TableType Nat
  init : Option (List BInstr) := none

/-- `global`. -/
structure Global where
  type : BGlobalType
  init : List BInstr

/-- `export`. -/
structure Export where
  name : String
  kind : ExternKind
  index : Nat
  deriving Repr, DecidableEq, Inhabited

/-- `elemmode` and `datamode`: active segments carry a table or memory index and an
offset expression. -/
inductive SegmentMode where
  | passive
  | active (index : Nat) (offset : List BInstr)
  | declare

/-- `elem`. -/
structure Elem where
  type : RefType Nat
  init : List (List BInstr)
  mode : SegmentMode

/-- `code`. -/
structure Code where
  locals : List BValType
  body : List BInstr
  priority : Option Priority := none

/-- `data`. `declare` is not a data mode; the writer rejects it. -/
structure Data where
  init : ByteArray
  mode : SegmentMode

/-- `names`: the `name` section's maps (`indirect` maps are per outer index). -/
structure Names where
  module : Option String := none
  functions : List (Nat × String) := []
  locals : List (Nat × List (Nat × String)) := []
  labels : List (Nat × List (Nat × String)) := []
  types : List (Nat × String) := []
  fields : List (Nat × List (Nat × String)) := []
  tags : List (Nat × String) := []
  globals : List (Nat × String) := []
  tables : List (Nat × String) := []
  memories : List (Nat × String) := []
  data : List (Nat × String) := []
  elem : List (Nat × String) := []
  deriving Inhabited

/-- `module_` of the binary instance. -/
structure Module where
  types : List BRecType := []
  imports : List ImportEntry := []
  functions : List Nat := []
  tables : List Table := []
  memories : List Limits := []
  tags : List Nat := []
  globals : List Global := []
  exports : List Export := []
  start : Option Nat := none
  elem : List Elem := []
  code : List Code := []
  data : List Data := []
  names : Names := {}
  /-- `target_features` entries: a prefix byte (`+` or `-`) and a feature name. -/
  targetFeatures : List (UInt8 × String) := []

/-- `flatten_binary_imports`. -/
def ImportEntry.flatten : ImportEntry → List Import
  | .single i => [i]
  | .group1 m items => items.map fun (n, d) => ⟨m, n, d⟩
  | .group2 m d names => names.map fun n => ⟨m, n, d⟩

/-- The number of imported functions: defined functions are numbered after them. -/
def Module.numFuncImports (m : Module) : Nat :=
  ((m.imports.flatMap ImportEntry.flatten).filter fun i =>
    match i.desc with | .func .. => true | _ => false).length

end Silmaril.Wasm.Wax.Full.Target
