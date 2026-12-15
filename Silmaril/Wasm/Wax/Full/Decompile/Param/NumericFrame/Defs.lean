module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericSource.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ETrees.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTrees.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody

open Wasm.Validation

/-- Slot zero returns i32, slot one i64. The two parameter lists are independent. -/
structure Frame where
  params : Wasm.IntType → List Wasm.IntType
  result : Wasm.IntType
  locals : List Wasm.IntType

namespace Frame

def sig (F : Frame) (t : Wasm.IntType) : NumSig := ((F.params t).map Wasm.NumType.int, .int t)

def slots (F : Frame) : List Wasm.IntType := F.params F.result ++ F.locals

def func (F : Frame) (code : List Wasm.Instr) : Wasm.Func :=
  ⟨tyIdx F.result, F.locals.map (fun t => .num (.int t)), code⟩

def core (F : Frame) (name : String) (code : List Wasm.Instr) : Wasm.Module :=
  { types := [sigRec (F.sig .i32), sigRec (F.sig .i64)]
    funcs := [F.func code]
    exports := [⟨name, .func (fidx 0)⟩] }

def ast (F : Frame) (name : String) (ws : List (Instr Loc)) : Module Loc :=
  [sigTypeField 0 (F.sig .i32), sigTypeField 1 (F.sig .i64),
   Convert.L (.func (Convert.ident (Convert.funcName 0))
     (some (Convert.ident (Convert.typeName (tyNum F.result)))) (some (sigFuncType (F.sig F.result)))
     (none, declsOf (F.params F.result).length (F.locals.map Wasm.NumType.int) ++ ws)
     [Convert.stringAttr "export" name])]

def context (F : Frame) : Context :=
  { types := [sigDef (F.sig .i32), sigDef (F.sig .i64)]
    funcs := [sigDef (F.sig F.result)]
    refs := [0] }

/-- The grammar context is independent of the body and export spelling. -/
def entry (F : Frame) : Context :=
  F.context.funcBody ((F.params F.result).map (fun t => .num (.int t))) [.num (.int F.result)]
    (F.locals.map fun t => ⟨.set, .num (.int t)⟩)

/-- Absolute local positions and the only callee's argument order. -/
structure Agrees (F : Frame) (C : Context) : Prop where
  locals : C.locals = F.slots.map (fun t => ⟨.set, .num (.int t)⟩)
  funcs : C.funcs = [sigDef (F.sig F.result)]

end Frame
end Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody
