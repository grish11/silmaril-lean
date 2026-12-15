module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody

open Wasm.Validation

/-- A caller's local vector and an ordered table of independently typed callees. -/
structure CallAgreement (F : Frame) (fs : List Frame) (C : Context) : Prop where
  locals : C.locals = F.slots.map (fun t => ⟨.set, .num (.int t)⟩)
  funcs : C.funcs = fs.map (fun G => sigDef (G.sig G.result))

def Frame.entryAt (F : Frame) (C : Context) : Context :=
  C.funcBody ((F.params F.result).map (fun t => .num (.int t))) [.num (.int F.result)]
    (F.locals.map fun t => ⟨.set, .num (.int t)⟩)

def Frame.field (F : Frame) (i : Nat) (name : String) (ws : List (Instr Loc)) :=
  Convert.L (.func (Convert.ident (Convert.funcName i))
    (some (Convert.ident (Convert.typeName (tyNum F.result)))) (some (sigFuncType (F.sig F.result)))
    (none, declsOf (F.params F.result).length (F.locals.map Wasm.NumType.int) ++ ws)
    [Convert.stringAttr "export" name] : ModuleField Loc)

/-- One exported function per type slot, in slot order. -/
structure Pair where
  params : Wasm.IntType → List Wasm.IntType
  locals : Wasm.IntType → List Wasm.IntType
  name : Wasm.IntType → String

namespace Pair

def frame (P : Pair) (t : Wasm.IntType) : Frame := ⟨P.params, t, P.locals t⟩
def table (P : Pair) := [P.frame .i32, P.frame .i64]

def context (P : Pair) : Context :=
  let ds := P.table.map fun F => sigDef (F.sig F.result)
  { types := ds, funcs := ds, refs := [0, 1] }

def entry (P : Pair) (t : Wasm.IntType) : Context := (P.frame t).entryAt P.context

def core (P : Pair) (a b : List Wasm.Instr) : Wasm.Module :=
  { types := P.table.map fun F => sigRec (F.sig F.result)
    funcs := [(P.frame .i32).func a, (P.frame .i64).func b]
    exports := [⟨P.name .i32, .func (fidx 0)⟩, ⟨P.name .i64, .func (fidx 1)⟩] }

def ast (P : Pair) (us vs : List (Instr Loc)) : Module Loc :=
  [sigTypeField 0 ((P.frame .i32).sig .i32), sigTypeField 1 ((P.frame .i64).sig .i64),
   (P.frame .i32).field 0 (P.name .i32) us, (P.frame .i64).field 1 (P.name .i64) vs]

end Pair
end Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody
