module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.LocalReads.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Registry.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Lower.BecomeReads

open Elab

/-- One occurrence of a local. The source and lowered names can differ. -/
structure Read where
  name : Ident
  loc : Loc
  width : Wasm.IntType
  emitted : String
  idx : Wasm.LocalIdx

def Read.ty (r : Read) : IValType :=
  match r.width with | .i32 => Elab.i32 | .i64 => Elab.i64

def Read.binaryType (r : Read) : Target.BValType :=
  match r.width with | .i32 => .i32 | .i64 => .i64

def Read.source (r : Read) : Instr Loc := .mk (.get r.name) r.loc {}

def Read.bound (r : Read) (s : State) : Prop :=
  ∃ a, s.locals.lookup r.name.desc = some a ∧ a.cell ∉ s.uninit ∧
    s.store.get a.cell = .valtype r.ty

/-- A direct call with arbitrary source spans and no hints. -/
structure Site where
  func : Ident
  funcLoc : Loc
  loc : Loc
  reads : List Read

def Site.source (p : Site) : Instr Loc :=
  .mk (.tailCall (.mk (.get p.func) p.funcLoc {}) (p.reads.map Read.source)) p.loc {}

/-- `ret` identifies the caller's settled i32 result cell, if any. -/
def Site.sig (p : Site) (ret : Option Cell) : FuncSig :=
  ⟨p.reads.map (·.ty.typ), ret.toList.map fun _ => .i32⟩

def Site.prepared (p : Site) (ret : Option Cell) (m : ModuleEnv) (s : State) : Prop :=
  s.locals.lookup p.func.desc = none ∧ m.functions.lookup p.func.desc = some (p.sig ret) ∧
  (∀ r ∈ p.reads, r.bound s) ∧ s.returns = ret.toList.toArray ∧
  (∀ c ∈ ret, s.store.get c = .valtype Elab.i32)

/-- Each occurrence gets a fresh cell, even when two occurrences read the same local. -/
def typedArgs : List Read → Nat → List TypedInstr
  | [], _ => []
  | r :: rs, c => .mk (.get r.name) ⟨#[c], r.loc⟩ {} :: typedArgs rs (c + 1)

def Site.typed (p : Site) (base : Nat) : TypedInstr :=
  .mk (.tailCall (.mk (.get p.func) ⟨#[], p.funcLoc⟩ {})
    (typedArgs p.reads base)) ⟨#[], p.loc⟩ {}

def pushReads (st : Store) (rs : List Read) : Store :=
  rs.foldl (fun a r => (a.make (.valtype r.ty)).2) st

def Site.after (p : Site) (ret : Option Cell) (s : State) : State :=
  let st := pushReads s.store p.reads
  { s with reachable := false, store := if ret.isSome then (st.make (.valtype Elab.i32)).2 else st }

def Site.text (p : Site) (info : TypeInfo) : List Target.TInstr :=
  p.reads.map (fun r => .localGet (.id r.emitted)) ++ [.returnCall (index info.remap p.func)]

/-- Lexical bindings on both sides of lowering. Name resolution requires a unique
    occurrence in the corresponding space. `j` counts imports as well as definitions. -/
def Site.names (p : Site) (info : TypeInfo) (u : LState) (e : Resolve.Env)
    (j : Wasm.FuncIdx) : Prop :=
  (∀ r ∈ p.reads, u.locals.lookup r.name.desc = some r.emitted) ∧
  (∀ r ∈ p.reads, e.locals.resolve "local" (.id r.emitted) = .ok r.idx.toNat) ∧
  e.funcs.resolve "function" (index info.remap p.func) = .ok j.toNat

/-- The three production runs share their intermediate terms and the final typing store.
    Lowering allocates no locals and resolution adds no implicit type uses. -/
def Site.Compiles (p : Site) (ret : Option Cell) (fr : List (String × String × Bool))
    (m : ModuleEnv) (s : State) (L : Lower.GC.LEnv) (info : TypeInfo) (u : LState)
    (e : Resolve.Env) (us : Resolve.TypeUses) (j : Wasm.FuncIdx) : Prop :=
  let i := p.typed s.store.nodes.size
  let s' := p.after ret s
  ((elabWith (configWith fr) p.source).run m).run s = .ok (i, s') ∧
  s'.store.nodes.size = s.store.nodes.size + p.reads.length + ret.toList.length ∧
  ((lowerWith (lanesWith L) i).run ⟨s'.store, info⟩).run u = .ok (p.text info, u) ∧
  Resolve.resolveBody e us (p.text info) =
    .ok (Binary.MultiFnFrame.LocalReads.tailBody (p.reads.map Read.idx) j, us)

end Silmaril.Wasm.Wax.Full.Lower.BecomeReads
