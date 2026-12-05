module

public import Silmaril.Wasm.Modules
public import Silmaril.Wasm.Wax.Full.Compile.Target.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Instr.Defs

@[expose] public section

/-! # Wax full lowering, T7: bridge between `Silmaril.Wasm.Module` and the target module

`Silmaril.Wasm.Module` is the repository's certified Core module: the input of
`Binaryen.Exe.encodeModule?` and `Validation.Check.validate?`, the output of
`Binary.Core.Decode.decode?`. `Target.Module` is the binary-instance module of the Wax
0.3.0 target (`Full.Compile.Target.Module`).

The target module records more than Core syntax can: how imports were grouped (the
compact import section), whether a table's initializer was written, per-function
compilation priorities, the `name` section and `target_features`. None of these change
the module's Core meaning, and none are dropped: `Layout` carries them beside the Core
module. The two conversions are

* `toTargetModule : Wasm.Module → Layout → Res Target.Module`, and
* `toCoreModule : Target.Module → Res (Wasm.Module × Layout)`,

and `Bridge.Module.Thms` proves `toCoreModule t = .ok (m, l) ↔ toTargetModule m l = .ok t`:
a target module is exactly a Core module together with its layout. `Layout.plain m` is
the layout with no metadata (single imports, abbreviated default table initializers),
which is what `toTarget` uses.

Beyond `Bridge.Instr`, the module-level non-representable cases are:

* an exact function import (custom descriptors) and the limits features (`NonRep.feature`);
* a declarative data segment (`NonRep.layout`: the target's `SegmentMode` admits
  `declare` for data, which the binary format and the writer reject);
* a target module whose function and code sections differ in length, and a layout whose
  lists do not match the module (`NonRep.layout`).
-/

namespace Silmaril.Wasm.Wax.Full.Bridge

/-! ## Imports and exports -/

def toTargetExternType : Wasm.ExternType → Target.ImportDesc
  | .func t => .func false t.toNat
  | .table t => .table (toTargetTableType t)
  | .memory m => .memory (toTargetMem m)
  | .global g => .global (toTargetGlobalType g)
  | .tag t => .tag t.toNat

def toCoreExternType : Target.ImportDesc → Res Wasm.ExternType
  | .func false t => do .ok (.func (← toCoreIdx "type index" t))
  | .func true _ => .error (.feature "exact function import")
  | .table t => do .ok (.table (← toCoreTableType t))
  | .memory l => do .ok (.memory (← toCoreMem l))
  | .global g => do .ok (.global (← toCoreGlobalType g))
  | .tag t => do .ok (.tag (← toCoreIdx "type index" t))

def toTargetImport (i : Wasm.Import) : Target.Import :=
  ⟨i.moduleName, i.name, toTargetExternType i.type⟩

def toCoreImport (i : Target.Import) : Res Wasm.Import := do
  .ok ⟨i.module, i.name, ← toCoreExternType i.desc⟩

/-- How one import entry was written: a plain import, or a compact-import-section group
with its module name (and, for `group2`, its shared description) and its length. -/
inductive ImportShape where
  | single
  | group1 (module : String) (count : Nat)
  | group2 (module : String) (desc : Target.ImportDesc) (count : Nat)
  deriving Repr, DecidableEq, Inhabited

def ImportShape.of : Target.ImportEntry → ImportShape
  | .single _ => .single
  | .group1 m items => .group1 m items.length
  | .group2 m d names => .group2 m d names.length

/-- Rebuild import entries from flat imports and their shapes, checking that each group's
members share its module name (and description). -/
def regroupImports : List ImportShape → List Target.Import → Res (List Target.ImportEntry)
  | [], [] => .ok []
  | [], _ :: _ => .error (.layout "more imports than the import layout lists")
  | .single :: sh, i :: is => do .ok (.single i :: (← regroupImports sh is))
  | .single :: _, [] => .error (.layout "fewer imports than the import layout lists")
  | .group1 m n :: sh, is =>
    if (is.take n).length = n ∧ (is.take n).all (·.module == m) then do
      .ok (.group1 m ((is.take n).map fun i => (i.name, i.desc)) :: (← regroupImports sh (is.drop n)))
    else .error (.layout "an import group does not match its imports")
  | .group2 m d n :: sh, is =>
    if (is.take n).length = n ∧ (is.take n).all (fun i => i.module == m && i.desc == d) then do
      .ok (.group2 m d ((is.take n).map (·.name)) :: (← regroupImports sh (is.drop n)))
    else .error (.layout "an import group does not match its imports")

def toTargetExport (e : Wasm.Export) : Target.Export :=
  match e.index with
  | .func i => ⟨e.name, .func, i.toNat⟩
  | .table i => ⟨e.name, .table, i.toNat⟩
  | .memory i => ⟨e.name, .memory, i.toNat⟩
  | .global i => ⟨e.name, .global, i.toNat⟩
  | .tag i => ⟨e.name, .tag, i.toNat⟩

def toCoreExport (e : Target.Export) : Res Wasm.Export := do
  let idx ← match e.kind with
    | .func => do .ok (.func (← toCoreIdx "function index" e.index))
    | .table => do .ok (.table (← toCoreIdx "table index" e.index))
    | .memory => do .ok (.memory (← toCoreIdx "memory index" e.index))
    | .global => do .ok (.global (← toCoreIdx "global index" e.index))
    | .tag => do .ok (.tag (← toCoreIdx "tag index" e.index))
  .ok ⟨e.name, idx⟩

/-! ## Definitions -/

/-- Functions: Core keeps a function's type with its body, the target splits them into the
function and code sections. `priorities` is the layout's per-function
`metadata.code.compilation_priority` entry. -/
def toTargetFuncs : List Wasm.Func → List (Option Target.Priority) →
    Res (List Nat × List Target.Code)
  | [], [] => .ok ([], [])
  | f :: fs, p :: ps => do
    let c : Target.Code := ⟨f.locals.map toTargetVal, ← toTargetInstrs f.body, p⟩
    let r ← toTargetFuncs fs ps
    .ok (f.type.toNat :: r.1, c :: r.2)
  | _, _ => .error (.layout "the priority list does not match the functions")

def toCoreFuncs : List Nat → List Target.Code →
    Res (List Wasm.Func × List (Option Target.Priority))
  | [], [] => .ok ([], [])
  | t :: ts, c :: cs => do
    let ty ← toCoreIdx "type index" t
    let ls ← mapRes toCoreVal c.locals
    let b ← toCoreInstrs c.body
    let r ← toCoreFuncs ts cs
    .ok (⟨ty, ls, b⟩ :: r.1, c.priority :: r.2)
  | _, _ => .error (.layout "the function and code sections differ in length")

/-- A table whose initializer is the default one for its element type. -/
def tableHasDefaultInit (t : Wasm.Table) : Bool :=
  match t.init with
  | [.refNull h] => h == t.type.element.heap
  | _ => false

/-- A table's initializer. With `abbreviated = true` the target table has none and the
Core table has the implicit `ref.null` of its element type, which is how the binary format
and the Core decoder read a table written without one. -/
def toTargetTableInit (t : Wasm.Table) : Bool → Res (Option (List Target.BInstr))
  | true =>
    if tableHasDefaultInit t then .ok none
    else .error (.layout "an abbreviated table's initializer is not its default")
  | false => do .ok (some (← toTargetInstrs t.init))

def toTargetTable (t : Wasm.Table) (abbreviated : Bool) : Res Target.Table := do
  .ok ⟨toTargetTableType t.type, ← toTargetTableInit t abbreviated⟩

def toCoreTable (t : Target.Table) : Res (Wasm.Table × Bool) := do
  let ty ← toCoreTableType t.type
  match t.init with
  | none => .ok (⟨ty, [.refNull ty.element.heap]⟩, true)
  | some e => do .ok (⟨ty, ← toCoreInstrs e⟩, false)

def toTargetTables : List Wasm.Table → List Bool → Res (List Target.Table)
  | [], [] => .ok []
  | t :: ts, a :: as => do .ok ((← toTargetTable t a) :: (← toTargetTables ts as))
  | _, _ => .error (.layout "the table layout does not match the tables")

def toCoreTables : List Target.Table → Res (List Wasm.Table × List Bool)
  | [] => .ok ([], [])
  | t :: ts => do
    let a ← toCoreTable t
    let r ← toCoreTables ts
    .ok (a.1 :: r.1, a.2 :: r.2)

def toTargetGlobal (g : Wasm.Global) : Res Target.Global := do
  .ok ⟨toTargetGlobalType g.type, ← toTargetInstrs g.init⟩

def toCoreGlobal (g : Target.Global) : Res Wasm.Global := do
  .ok ⟨← toCoreGlobalType g.type, ← toCoreInstrs g.init⟩

def toTargetElem (e : Wasm.Elem) : Res Target.Elem := do
  let init ← mapRes toTargetInstrs e.init
  let mode ← match e.mode with
    | .passive => .ok .passive
    | .declarative => .ok .declare
    | .active x off => do .ok (.active x.toNat (← toTargetInstrs off))
  .ok ⟨toTargetRef e.type, init, mode⟩

def toCoreElem (e : Target.Elem) : Res Wasm.Elem := do
  let ty ← toCoreRef e.type
  let init ← mapRes toCoreInstrs e.init
  let mode ← match e.mode with
    | .passive => .ok .passive
    | .declare => .ok .declarative
    | .active x off => do .ok (.active (← toCoreIdx "table index" x) (← toCoreInstrs off))
  .ok ⟨ty, init, mode⟩

def toTargetData (d : Wasm.Data) : Res Target.Data := do
  let mode ← match d.mode with
    | .passive => .ok .passive
    | .active x off => do .ok (.active x.toNat (← toTargetInstrs off))
  .ok ⟨d.bytes, mode⟩

def toCoreData (d : Target.Data) : Res Wasm.Data := do
  let mode ← match d.mode with
    | .passive => .ok .passive
    | .active x off => do .ok (.active (← toCoreIdx "memory index" x) (← toCoreInstrs off))
    | .declare => .error (.layout "a declarative data segment")
  .ok ⟨d.init, mode⟩

/-! ## Modules -/

/-- What a target module records beyond its Core module. -/
structure Layout where
  /-- One shape per import entry. -/
  imports : List ImportShape := []
  /-- One flag per table: `true` when the table is written without an initializer. -/
  tableInit : List Bool := []
  /-- One entry per defined function (`metadata.code.compilation_priority`). -/
  priorities : List (Option Target.Priority) := []
  /-- The `name` section. -/
  names : Target.Names := {}
  /-- The `target_features` section. -/
  targetFeatures : List (UInt8 × String) := []
  deriving Inhabited

/-- The layout without metadata: every import single, a table's initializer written
only when it is not the default, no priorities, names or features. -/
def Layout.plain (m : Wasm.Module) : Layout where
  imports := m.imports.map fun _ => .single
  tableInit := m.tables.map tableHasDefaultInit
  priorities := m.funcs.map fun _ => none

def toTargetModule (m : Wasm.Module) (l : Layout) : Res Target.Module := do
  let types ← mapRes toTargetRec m.types
  let imports ← regroupImports l.imports (m.imports.map toTargetImport)
  let fc ← toTargetFuncs m.funcs l.priorities
  let tables ← toTargetTables m.tables l.tableInit
  let globals ← mapRes toTargetGlobal m.globals
  let elem ← mapRes toTargetElem m.elems
  let data ← mapRes toTargetData m.data
  .ok { types, imports, functions := fc.1, tables, memories := m.memories.map toTargetMem
        tags := m.tags.map (·.toNat), globals, exports := m.exports.map toTargetExport
        start := m.start.map (·.toNat), elem, code := fc.2, data, names := l.names
        targetFeatures := l.targetFeatures }

def toCoreModule (t : Target.Module) : Res (Wasm.Module × Layout) := do
  let types ← mapRes toCoreRec t.types
  let imports ← mapRes toCoreImport (t.imports.flatMap Target.ImportEntry.flatten)
  let fc ← toCoreFuncs t.functions t.code
  let tables ← toCoreTables t.tables
  let memories ← mapRes toCoreMem t.memories
  let tags ← mapRes (toCoreIdx "type index") t.tags
  let globals ← mapRes toCoreGlobal t.globals
  let exports ← mapRes toCoreExport t.exports
  let start ← optRes (toCoreIdx "function index") t.start
  let elems ← mapRes toCoreElem t.elem
  let data ← mapRes toCoreData t.data
  .ok ({ types, imports, tags, globals, memories, tables := tables.1, funcs := fc.1, data,
         elems, start, exports },
       { imports := t.imports.map ImportShape.of, tableInit := tables.2, priorities := fc.2,
         names := t.names, targetFeatures := t.targetFeatures })

/-- Embed a Core module with no metadata. -/
def toTarget (m : Wasm.Module) : Res Target.Module := toTargetModule m (Layout.plain m)

end Silmaril.Wasm.Wax.Full.Bridge
