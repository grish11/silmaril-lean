module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.BecomeReads.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Lower.BecomeEnv

open Elab BecomeReads

structure Param where
  id : Ident
  width : Wasm.IntType

def Param.name (a : Param) : String := a.id.desc
def Param.ty (a : Param) : IValType :=
  match a.width with | .i32 => Elab.i32 | .i64 => Elab.i64
def Param.bin (a : Param) : Target.BValType :=
  match a.width with | .i32 => .i32 | .i64 => .i64

/-- One explicit, final function type in its own recursion group. -/
structure Signature where
  id : Ident
  ps : List Param
  hasResult : Bool

def Signature.name (t : Signature) : String := t.id.desc
def Signature.ret (t : Signature) : Option Cell :=
  if t.hasResult then some t.ps.length else none

def Signature.source (t : Signature) : FuncType :=
  ⟨t.ps.map fun a => ⟨(some a.id, a.ty.typ), a.id.loc⟩, if t.hasResult then [.i32] else []⟩

def Signature.decl (t : Signature) : RecType :=
  [⟨(t.id, ⟨.func t.source, none, true, none, none⟩), t.id.loc⟩]

def Signature.field (t : Signature) : Located (ModuleField Loc) :=
  ⟨.type_ t.decl, t.id.loc⟩

def Signature.text (t : Signature) (r : String → String) : Target.Text.ModuleField :=
  .types #[(some t.name, { typ := .func (funcType r t.source), supertype := none, final := true })]

def Signature.bin (t : Signature) : Target.BFuncType :=
  ⟨(t.ps.map fun a => (none, a.bin)).toArray, if t.hasResult then #[.i32] else #[]⟩

def Signature.group (t : Signature) : Target.BRecType :=
  #[(none, { typ := .func t.bin, supertype := none, final := true })]

/-- Private definition with an explicit type use and named inline parameters. -/
structure Decl where
  id : Ident
  sig : Signature
  slot : Nat
  body : List (Instr Loc)

def Decl.name (d : Decl) : String := d.id.desc
def Decl.field (d : Decl) : Located (ModuleField Loc) :=
  ⟨.func d.id (some d.sig.id) (some d.sig.source) (none, d.body) [], d.id.loc⟩

def Decl.useType (d : Decl) (r : String → String) : Target.TTypeUse :=
  (some (index r d.sig.id), some (funcType r d.sig.source))

/-- The declaration passes ignore the bodies. The text bodies are arbitrary. -/
def fields (ts : List Signature) (fs : List Decl) : Module Loc :=
  ts.map Signature.field ++ fs.map Decl.field

def textFields (ts : List Signature) (fs : List Decl) (r : String → String)
    (body : Decl → List Target.TInstr) : List Target.Text.ModuleField :=
  ts.map (·.text r) ++ fs.map fun d => .func (some d.name) (d.useType r) [] (body d) [] none

def table (ts : List Signature) (base : Nat := 0) : List (Nat × Target.BFuncType) :=
  (ts.zipIdx base).map fun (t, i) => (i, t.bin)

def spaces (ts : List Signature) (fs : List Decl) : Resolve.Env :=
  { types := (ts.map (some ∘ Signature.name)).toArray, funcs := (fs.map (some ∘ Decl.name)).toArray }

def scope (ts : List Signature) (fs : List Decl) : Resolve.Env :=
  { spaces ts fs with funcTypes := table ts }

def localScope (ts : List Signature) (fs : List Decl) (t : Signature) (r : String → String) :
    Resolve.Env :=
  { scope ts fs with locals := ((funcType r t.source).params.toList.map Prod.fst).toArray }

/-- Only the declaration sections are needed for the entry verdict. -/
def sections (ts : List Signature) (fs : List Decl) : Target.Module :=
  { types := ts.map Signature.group, functions := fs.map Decl.slot }

/-- Parameter and result setup inside `elabFuncWith`, before the body continuation. -/
def enter (t : Signature) (loc : Loc) : ElabM Unit := do
  for (n, v) in t.source.params.map (·.desc) do
    if let some n := n then bindLocal n.desc (← fresh (.valtype (← resolveValType n.loc v))) n.loc
  let rets ← t.source.results.mapM fun v => do fresh (.valtype (← resolveValType loc v))
  modify fun s => { s with returns := rets.toArray }

/-- Initial namespace and parameter bindings of the unlabelled `lowerFuncWith`. -/
def lowerEntry (t : Signature) : LState :=
  t.source.params.foldl (fun s a => match a.desc.1 with
    | some n => let (w, ns) := s.ns.add n.desc; { s with ns, locals := (n.desc, w) :: s.locals }
    | none => s) {}

/-- A slot is a position in the ordered type declarations. Its name is explicit
    in the function AST. Equal signatures need not use the same name or position. -/
structure Ordered (ts : List Signature) (fs : List Decl) : Prop where
  types : (ts.map Signature.name).Nodup
  funcs : (fs.map Decl.name).Nodup
  slots : ∀ d ∈ fs, ts[d.slot]? = some d.sig ∧ d.sig.name.startsWith "<func:" = false

/-- Lexical and typing premises at one call. Parameter positions may repeat. -/
structure Call (p : Site) (caller callee : Decl) : Prop where
  params : (caller.sig.ps.map Param.name).Nodup
  fresh : ∀ a ∈ caller.sig.ps, a.name ∉ reservedWords
  direct : callee.name ∉ caller.sig.ps.map Param.name
  plain : callee.name.startsWith "<func:" = false
  target : p.func.desc = callee.name
  reads : ∀ r ∈ p.reads, ∃ a, caller.sig.ps[r.idx.toNat]? = some a ∧
    r.name.desc = a.name ∧ r.emitted = a.name ∧ r.width = a.width
  inputs : p.reads.map Read.width = callee.sig.ps.map Param.width
  result : caller.sig.hasResult = callee.sig.hasResult

/-- Exact parameter positions in the elaborator, lowering namespace and resolver.
    A result cell, when present, follows the parameters. -/
structure Entry (t : Signature) (s : State) (e : Resolve.Env) : Prop where
  size : s.store.nodes.size = t.ps.length + t.ret.toList.length
  initialized : s.uninit = []
  returns : s.returns = t.ret.toList.toArray
  settled : ∀ c ∈ t.ret, s.store.get c = .valtype Elab.i32
  keys : s.locals.map Prod.fst = (t.ps.map Param.name).reverse
  params : ∀ (i : Nat) a, t.ps[i]? = some a →
    s.locals.lookup a.name = some ⟨i, a.id.loc⟩ ∧ s.store.get i = .valtype a.ty ∧
    (lowerEntry t).locals.lookup a.name = some a.name ∧
    e.locals.resolve "local" (.id a.name) = .ok i

/-- The production declaration passes on the text headers. Every singleton type
    is eligible for reuse, but explicit uses never intern by signature. -/
structure Declarations (ts : List Signature) (fs : List Decl) (R : Reuse)
    (body : Decl → List Target.TInstr) (us : Resolve.TypeUses) : Prop where
  typeFields : ∀ t ∈ ts,
    (Target.Text.ModuleField.types <$> recType R.remap t.decl) = .ok (t.text R.remap)
  indices : Resolve.spaces (textFields ts fs R.remap body) = .ok (spaces ts fs)
  types : Resolve.explicitTypes (spaces ts fs) (textFields ts fs R.remap body) =
    .ok ((sections ts fs).types, table ts, table ts)
  functions :
    (Resolve.resolveDecls (scope ts fs) (Resolve.funcDecls (textFields ts fs R.remap body))).run us =
      .ok ((sections ts fs).functions, us)

/-- Both function drivers factor through the stated entry environments.
    Neither equation asserts success of the body continuation. -/
structure Setup (ts : List Signature) (fs : List Decl) (f : Decl) (R : Reuse)
    (tys : List (String × SubType)) (m : ModuleEnv) (s : State) : Prop where
  collected : collectEnv (fields ts fs) = .ok (tys, m)
  functions : m.functions = fs.map (fun d => (d.name, sigOf d.sig.source))
  entered : enter f.sig f.id.loc m {} = .ok ((), s)
  bindings : Entry f.sig s (localScope ts fs f.sig R.remap)
  elaboration : ∀ cfg, Elab.run m (elabFuncWith cfg (f.sig.source.params.map (·.desc))
      f.sig.source.results f.body f.id.loc) =
    (elabFuncWithBody cfg f.sig.source.results f.body f.id.loc none s.returns m s).map
      (fun (is, st) => (is, st.store))
  lowering : ∀ lanes t is, lowerFuncWith lanes t f.id (some f.sig.id) (some f.sig.source) is [] =
    ((is.mapM (lowerWith lanes)) t (lowerEntry f.sig)).map (fun (code, st) =>
      .func (some f.name) (f.useType t.info.remap) st.allocated.reverse code.flatten [] none)

end Silmaril.Wasm.Wax.Full.Lower.BecomeEnv
