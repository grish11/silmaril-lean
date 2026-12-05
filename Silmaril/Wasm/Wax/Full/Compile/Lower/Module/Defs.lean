module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Registry.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Target.Walk.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Check.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.HashOrder.Defs

@[expose] public section

/-! # Module integration: Wax module → text module (vertical slice)

The module-level driver: `Typing.f` followed by `To_wasm.module_`, from
`src/lib-wax/typing.ml` and `src/lib-conversion/to_wasm.ml` of
[ocsigen/wax](https://github.com/ocsigen/wax/tree/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047)
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`). It takes a parsed full-Wax module
(`Full.Syntax`) and produces the text-instance module (`Target.TextModule`). The text
resolver (T3) then turns that into a binary `Output`, and the WAT printer (T4) prints it.

The fields handled:
* type definitions and value-type aliases;
* functions (body elaborated with the registered lanes, then lowered);
* globals, with an annotated or an inferred type;
* single imports of functions, globals, memories, tables and tags;
* import blocks, flattened unless compact imports are enabled, in which case a block
  of two or more becomes one per-item group;
* memories without data, and tags;
* module annotations (`#![module = …]`, `#![feature = …]`).

Each field also brings its sibling fields: inline exports, guarded exports and
`#[start]`. Field order follows upstream: features first, imports moved to the front
when a definition precedes one (`reorder_imports`, without conditionals).

Data and element segments, tables with initializers, memory data, conditional fields
(`#[if]`), and the declarative element segment that `ref.func` needs are not handled
yet. They are reported, never dropped.

The environment is built in source order:
* functions and imports are visible everywhere;
* a global is visible to the globals after it and to every function body.
-/

namespace Silmaril.Wasm.Wax.Full.Lower

open Target Elab

/-- Module options: `-X compact-import-section`, and the `-X` features the lanes read
(`custom-descriptors`). -/
structure ModuleOptions where
  compactImports : Bool := false
  features : List (Full.Feature × Bool) := []

/-- The function type a declaration refers to: its signature, or its named type. -/
def funcSigOf (types : List (String × SubType)) (typ : Option Ident) (sign : Option FuncType) :
    Except String FuncType :=
  match sign, typ with
  | some s, _ => .ok s
  | none, some t => match types.lookup t.desc with
    | some { typ := .func f, .. } => .ok f
    | _ => .error s!"`{t.desc}` is not a function type"
  | none, none => .ok ⟨[], []⟩

def sigOf (f : FuncType) : FuncSig := ⟨f.params.map (·.desc.2), f.results⟩

def addrType : AddrType → Target.AddressType | .i32 => .i32 | .i64 => .i64

def limitsOf (a : AddrType) (l : Option Full.Limits) (page : Option Nat) (shared : Bool) : Target.Limits :=
  let (mi, ma) := l.getD (0, none)
  { min := mi.toNat, max := ma.map (·.toNat), addressType := addrType a, pageSizeLog2 := page, shared }

/-- `import_name`: `#[import = "n"]`, else the declared name. -/
def importName (d : ImportDecl) : Except String String :=
  match d.attributes.find? fun a => a.name == "import" && (stringValue? a.value).isSome with
  | some a => (stringValue? a.value).getD (.ok d.id.desc)
  | none => .ok d.id.desc

/-- `import_desc_and_kind`. -/
def importDesc (remap : String → String) (d : ImportDecl) : Text.ImportDesc × ExternKind :=
  match d.kind with
  | .func typ sign exact =>
    (.func exact (typ.map (index remap), sign.map (funcType remap)), .func)
  | .global m t => (.global (globalType remap m t), .global)
  | .tag typ sign => (.tag (typ.map (index remap), sign.map (funcType remap)), .tag)
  | .memory a l p sh => (.memory (limitsOf a l p sh), .memory)
  | .table a rt l => (.table ⟨limitsOf a l none false, refType remap rt⟩, .table)

/-- The module-wide environment of a module, in source order. Global types that need
inference are filled in by `lowerModule` as it goes. -/
def collectEnv (fields : List (Located (ModuleField Loc))) : Except String (List (String × SubType) × ModuleEnv) := do
  let mut types : List (String × SubType) := []
  let mut env : ModuleEnv := {}
  for f in fields do
    match f.desc with
    | .type_ r => types := types ++ r.map fun m => (m.desc.1.desc, m.desc.2)
    | .typeAlias n t => env := { env with aliases := env.aliases ++ [(n.desc, t)] }
    | _ => pure ()
  for f in fields do
    let imported : List ImportDecl := match f.desc with
      | .import_ _ d => [d.desc]
      | .importGroup _ ds => ds.map (·.desc)
      | _ => []
    for d in imported do
      if let .func typ sign _ := d.kind then
        let s ← funcSigOf types typ sign
        env := { env with functions := env.functions ++ [(d.id.desc, sigOf s)] }
        -- An imported function with an inline signature also declares `<func:f>`.
        if typ.isNone then
          types := types ++ [(s!"<func:{d.id.desc}>", ⟨.func s, none, true, none, none⟩)]
      if let .global m t := d.kind then
        env := { env with globals := env.globals ++ [(d.id.desc, m, t)] }
      if let .tag typ sign := d.kind then
        env := { env with tags := env.tags ++ [(d.id.desc, ← funcSigOf types typ sign)] }
      if let .memory a _ p sh := d.kind then
        env := { env with memories := env.memories ++ [(d.id.desc, a, p, sh)] }
      if let .table a rt _ := d.kind then
        env := { env with tables := env.tables ++ [(d.id.desc, a, rt)] }
    match f.desc with
    | .func n typ sign _ _ =>
      let s ← funcSigOf types typ sign
      env := { env with functions := env.functions ++ [(n.desc, sigOf s)] }
      -- `fundecl_typ`: an inline signature declares the type `<func:f>` (`add_type`).
      if typ.isNone then
        let st : SubType := ⟨.func s, none, true, none, none⟩
        types := types ++ [(s!"<func:{n.desc}>", st)]
    | .tag n typ sign _ =>
      env := { env with tags := env.tags ++ [(n.desc, ← funcSigOf types typ sign)] }
    | .memory n a _ p sh data _ =>
      env := { env with memories := env.memories ++ [(n.desc, a, p, sh)],
                        datas := env.datas ++ data.filterMap (·.name.map (·.desc)) }
    | .table n a rt _ _ _ => env := { env with tables := env.tables ++ [(n.desc, a, rt)] }
    | .elem n rt _ _ _ => env := { env with elems := env.elems ++ [(n.desc, rt)] }
    | .data (some n) _ _ _ => env := { env with datas := env.datas ++ [n.desc] }
    | _ => pure ()
  return (types, { env with types })

def liftDiag {α : Type} (e : Except Diag α) : Except String α :=
  e.mapError fun d => s!"{d.loc.start}-{d.loc.stop}: {d.message}"

/-- Whether a text field is an import (`reorder_is_import`) or a definition
(`reorder_defines`). -/
def isImportField : Text.ModuleField → Bool
  | .import_ .. | .importGroup1 .. | .importGroup2 .. => true
  | _ => false
def isDefiningField : Text.ModuleField → Bool
  | .func .. | .memory .. | .table .. | .tag .. | .global .. | .stringGlobal .. => true
  | _ => false

/-- `reorder_imports` for a module without conditionals: imports move to the front,
stably, only when some definition precedes an import. -/
def reorderImports (fs : List Text.ModuleField) : List Text.ModuleField :=
  let needs := (fs.foldl (fun (seenDef, need) f =>
    (seenDef || isDefiningField f, need || (seenDef && isImportField f))) (false, false)).2
  if needs then fs.filter isImportField ++ fs.filter (!isImportField ·) else fs

/-- `register_function`: each function's reference type name (declared, or the
synthesized `<func:f>` of an inline signature) and whether references to it are exact. -/
def funcRefsOf (fields : List (Located (ModuleField Loc))) : List (String × String × Bool) :=
  fields.flatMap fun f => match f.desc with
    | .func n typ _ _ _ => [(n.desc, (typ.map (·.desc)).getD s!"<func:{n.desc}>", false)]
    | .import_ _ d => imp d.desc
    | .importGroup _ ds => ds.flatMap (imp ·.desc)
    | _ => []
where
  imp (d : ImportDecl) : List (String × String × Bool) := match d.kind with
    | .func typ _ exact => [(d.id.desc, (typ.map (·.desc)).getD s!"<func:{d.id.desc}>", exact)]
    | _ => []

/-! ## Synthesized types and the declarative segment

The typer names some types it creates: `<func:f>` for the type of a function declared
with an inline signature and used as a value, and `<string>` for the default string
array. The lowering refers to them by name. `To_wasm.module_` then emits each one that
is referenced as an extra type definition after the module's fields (`extra_types`),
followed by a declarative element segment listing the functions used as values inside
function bodies (`elem_declare`). The reference compiler does not reuse a declared type
for `<func:f>`, even an identical one: `type ft = fn(x: i32) -> i32` does not replace
`<func:id>`. -/

def heapRef : Target.HeapType TIdx → List String
  | .type (.id n) | .exact (.id n) => [n]
  | _ => []

def valRef : TValType → List String
  | .ref r => heapRef r.typ
  | _ => []

/-- The type names an instruction refers to (not its nested instructions). -/
def typeRefs : TInstr → List String
  | .callRef (.id t) | .returnCallRef (.id t) => [t]
  | .callIndirect _ (some (.id t), _) | .returnCallIndirect _ (some (.id t), _) => [t]
  | .refNull h => heapRef h
  | .refTest r | .refCast r | .refCastDescEq r => heapRef r.typ
  | .brOnCast _ a b | .brOnCastFail _ a b | .brOnCastDescEq _ a b | .brOnCastDescEqFail _ a b =>
    heapRef a.typ ++ heapRef b.typ
  | .structNew (.id t) | .structNewDefault (.id t) | .structNewDesc (.id t)
  | .structNewDefaultDesc (.id t) | .structGet _ (.id t) _ | .structSet (.id t) _
  | .arrayNew (.id t) | .arrayNewDefault (.id t) | .arrayNewFixed (.id t) _
  | .arrayNewData (.id t) _ | .arrayNewElem (.id t) _ | .arrayGet _ (.id t) | .arraySet (.id t)
  | .arrayFill (.id t) | .arrayInitData (.id t) _ | .arrayInitElem (.id t) _
  | .contNew (.id t) | .refGetDesc (.id t) => [t]
  | .arrayCopy (.id a) (.id b) | .contBind (.id a) (.id b) => [a, b]
  | .select (some ts) => ts.flatMap valRef
  | .block _ (some (.typeUse (some (.id t), _))) _ | .loop _ (some (.typeUse (some (.id t), _))) _
  | .if _ (some (.typeUse (some (.id t), _))) _ _ => [t]
  | _ => []

/-- The instructions of a text field's bodies and initializers. -/
def fieldInstrs : Text.ModuleField → List TInstr
  | .func _ _ _ body _ _ => preorderList body
  | .global _ _ init _ => preorderList init
  | _ => []

/-- `ref.func` targets in a list of instructions. -/
def refFuncs (is : List TInstr) : List String :=
  is.filterMap fun | .refFunc (.id f) => some f | _ => none

/-- `extra_types` and `elem_declare` for the lowered fields. `sigs` gives each function
declared with an inline signature. -/
def synthesizedFields (remap : String → String) (sigs : List (String × FuncType))
    (fields : List Text.ModuleField) : List Text.ModuleField :=
  let insns := fields.flatMap fieldInstrs
  -- Both lists come out in the reference's hash-table traversal order (`HashOrder`).
  let referenced := HashOrder.foldOrder ((insns.flatMap typeRefs).filter (·.startsWith "<func:"))
  let extra := referenced.filterMap fun n =>
    let f := ((n.drop 6).dropEnd 1).toString
    (sigs.lookup f).map fun sg =>
      Text.ModuleField.types #[(some n, { typ := .func (funcType remap sg), supertype := none, final := true })]
  -- `elem_declare`: functions used as values inside functions and not outside.
  let inFuncs := (fields.flatMap fun | .func _ _ _ b _ _ => refFuncs (preorderList b) | _ => []).eraseDups
  let outside := fields.flatMap fun | .global _ _ init _ => refFuncs (preorderList init) | _ => []
  let declared := (HashOrder.foldOrder inFuncs).filter (!outside.contains ·)
  let elem : List Text.ModuleField :=
    if declared.isEmpty then [] else
      [.elem none ⟨false, .func⟩ (declared.map fun f => [.refFunc (.id f)]) .declare]
  extra ++ elem

/-- `expand_splices`: replace the leading `..` of a struct with its supertype's fields.
Groups are expanded in source order, and members within a group too, so a parent is
already expanded when a child inherits from it. A supertype later in the same group (or
the type itself) contributes nothing: it is reported as unbound by the type-section
check. -/
def expandSplices (m : Module Loc) : Except String (Module Loc) := do
  let mut done : List (String × SubType) := []
  let mut out : Module Loc := []
  for f in m do
    match f.desc with
    | .type_ r =>
      let mut group : List (String × SubType) := []
      let mut r' : RecType := []
      for x in r do
        let (n, st) := x.desc
        let mut st := st
        if let .struct (s :: delta) := st.typ then
          if isSpliceField s then
            let parent ← match st.supertype with
              | none => throw s!"{s.loc.start}-{s.loc.stop}: `..` requires a supertype to inherit fields from (write `type t: super = \{ .., ... }`)."
              | some sup =>
                -- An earlier member of this group, else an earlier group.
                match group.lookup sup.desc <|> (if r.any (·.desc.1.desc == sup.desc) then none
                    else done.lookup sup.desc) with
                | some { typ := .struct pf, .. } => pure pf
                | some _ => throw s!"{sup.loc.start}-{sup.loc.stop}: `..` can only inherit fields from a struct supertype; '{sup.desc}' is not a struct."
                | none => pure []
            st := { st with typ := .struct (parent ++ delta) }
        group := group ++ [(n.desc, st)]
        r' := r' ++ [{ x with desc := (n, st) }]
      done := done ++ group
      out := out ++ [{ f with desc := .type_ r' }]
    | _ => out := out ++ [f]
  return out

/-- An imported function declared with an inline signature. -/
def importSig (d : ImportDecl) : List (String × FuncType) := match d.kind with
  | .func none (some sg) _ => [(d.id.desc, sg)]
  | _ => []

/-- `module_`: elaborate and lower a whole module. -/
def lowerModule (m : Module Loc) (opts : ModuleOptions := {}) : Except String Text.Module := do
  let m ← expandSplices m
  Check.checkModule m
  let (types, env0) ← collectEnv m
  -- `-X custom-descriptors`, or a module that declares it (`apply_declared_features`).
  let declared := m.any fun f => match f.desc with
    | .moduleAnnotation attrs => attrs.any fun a =>
        a.name == "feature" && (stringValue? a.value).any (fun r => r.toOption == some "custom-descriptors")
    | _ => false
  let cli := (opts.features.reverse.find? (·.1 == .customDescriptors)).map (·.2)
  let cd := declared || cli.getD false
  Check.checkFeatures m declared (cli == some false) cd
  let cfg := configWith (funcRefsOf m) cd
  -- The gc lowering reads the element-segment names and the `describes` clauses.
  let L : GC.LEnv :=
    { elems := env0.elems.map (·.1)
      describes := types.filterMap fun (n, st) => st.describes.map fun d => (n, d.desc) }
  let lanesL := Lower.lanesWith L
  -- `struct_field_names`: the declared field names of each struct type.
  let info : TypeInfo :=
    { structFields := fun n => match types.lookup n with
        | some { typ := .struct fs, .. } => some (fs.map (·.desc.1.desc))
        | _ => none }
  let remap : String → String := id
  let mut env := env0
  let mut out : List Text.ModuleField := []
  let mut name : Option String := none
  for f in m do
    match f.desc with
    | .type_ r =>
      let rt ← recType remap r
      out := out ++ [.types rt]
    | .typeAlias n t => out := out ++ [.typeAlias n.desc (valType remap t)]
    | .func n typ sign (label, body) attrs =>
      let s ← funcSigOf types typ sign
      let params := s.params.map (·.desc)
      let (typed, store) ← liftDiag (Elab.run env (elabFuncWith cfg params s.results body f.loc label))
      let field ← lowerFuncWith lanesL ⟨store, info⟩ n typ sign typed attrs label
      let guarded ← guardedExportFields .func n.desc attrs
      out := out ++ [field] ++ startFields n.desc attrs ++ guarded
    | .global n mutable typ init attrs =>
      let ((ty, code), _) ← liftDiag <| Elab.run env do
        let i' ← elabWith cfg init
        let c ← one i'
        let ity ← match typ with
          | some t => do let it ← resolveValType f.loc t; checkWith (mkHooks cfg) f.loc c it; pure it
          | none => resolveOmitted f.loc c
        let store := (← get).store
        if let .error e := Check.constant ⟨store, {}⟩ (env.globals.map fun (g, m, _) => (g, m)) i' then
          fail f.loc e
        match ((lowerWith lanesL i').run ⟨store, info⟩).run {} with
        | .ok (code, _) => pure ((typ.getD ity.toValType), code)
        | .error e => fail f.loc e
      env := { env with globals := env.globals ++ [(n.desc, mutable, ty)] }
      let guarded ← guardedExportFields .global n.desc attrs
      out := out ++ [.global (some n.desc) (globalType remap mutable ty) code (← exports n.desc attrs)] ++ guarded
    | .tag n typ sign attrs =>
      let guarded ← guardedExportFields .tag n.desc attrs
      out := out ++ [.tag (some n.desc) (typ.map (index remap), sign.map (funcType remap))
        (← exports n.desc attrs)] ++ guarded
    | .memory n a l p sh data attrs =>
      unless data.isEmpty do throw "memory data segments are not lowered yet (module lane)"
      out := out ++ [.memory (some n.desc) (limitsOf a l p sh) none (← exports n.desc attrs)]
    | .import_ md d =>
      let (desc, kind) := importDesc remap d.desc
      let imp : Text.ModuleField :=
        .import_ (← wasmName "an import module name" md.desc) (← importName d.desc) (some d.desc.id.desc) desc (← exports d.desc.id.desc d.desc.attributes)
      out := out ++ [imp] ++ startFields d.desc.id.desc d.desc.attributes ++
        (← guardedExportFields kind d.desc.id.desc d.desc.attributes)
    | .importGroup md ds =>
      if opts.compactImports && ds.length ≥ 2 then
        let items ← ds.mapM fun d => do
          return ((← importName d.desc), some d.desc.id.desc, (importDesc remap d.desc).1)
        let siblings ← ds.flatMapM fun d => do
          let k := (importDesc remap d.desc).2
          return (← inlineExportFields k d.desc.id.desc d.desc.attributes) ++
            startFields d.desc.id.desc d.desc.attributes ++
            (← guardedExportFields k d.desc.id.desc d.desc.attributes)
        out := out ++ [.importGroup1 (← wasmName "an import module name" md.desc) items] ++ siblings
      else
        let mut imps := []
        let mut sibs := []
        for d in ds do
          let (desc, kind) := importDesc remap d.desc
          imps := imps ++ [Text.ModuleField.import_ (← wasmName "an import module name" md.desc) (← importName d.desc) (some d.desc.id.desc)
            desc (← exports d.desc.id.desc d.desc.attributes)]
          sibs := sibs ++ startFields d.desc.id.desc d.desc.attributes ++
            (← guardedExportFields kind d.desc.id.desc d.desc.attributes)
        out := out ++ imps ++ sibs
    | .moduleAnnotation attrs =>
      if name.isNone then name ← moduleName attrs
    | .data .. | .elem .. => throw "data and element segments are not lowered yet (module lane)"
    | .table .. => throw "tables are not lowered yet (module lane)"
    | .conditional .. => throw "conditional fields are not lowered yet (module lane)"
  let sigs := m.flatMap fun f => match f.desc with
    | .func n none (some sg) _ _ => [(n.desc, sg)]
    | .import_ _ d => importSig d.desc
    | .importGroup _ ds => ds.flatMap (importSig ·.desc)
    | _ => []
  out := out ++ synthesizedFields remap sigs out
  return { name, fields := (← featureAnnotations m) ++ reorderImports out }

end Silmaril.Wasm.Wax.Full.Lower
