module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsRoundTrip.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip

open Fragment.ParseGrammar.Proofs.GL FuncTypeParamsParse FuncTypeParamsRoundTrip

def intSpelling : Wasm.IntType → SType
  | .i32 => .i32
  | .i64 => .i64

def namedItems (ps : List SParam) : List PItem := ps.map (fun p => (some p.name, p.type))

/-- A defined, exported function with named parameters and a single integer result. -/
def namedTarget (name f tn : String) (ps : List SParam) (t : Wasm.IntType)
    (ws : List (Instr Loc)) : Located (ModuleField Loc) :=
  Convert.L (.func (Convert.ident f) (some (Convert.ident tn))
    (some (funcTypeP (namedItems ps) [intSpelling t])) (none, ws) (expAttrs (some name)))

end Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip
