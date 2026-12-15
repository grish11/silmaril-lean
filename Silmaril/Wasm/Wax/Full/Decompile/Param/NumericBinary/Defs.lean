module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericSource.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTrees.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DFn.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerFuncOwner.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody

/-- One exported function. Both binary signature slots remain present,
including the unused width. The body is an arbitrary Core instruction list. -/
def binaryModule (name : String) (t : Wasm.IntType) (nl : Nat) (code : List Wasm.Instr) :
    Wasm.Module :=
  { types := [⟨[binSubType .i32]⟩, ⟨[binSubType .i64]⟩]
    funcs := [⟨tyIdx t, List.replicate nl (.num (.int t)), code⟩]
    exports := [⟨name, .func (fidx 0)⟩] }

/-- Insert the declared locals ahead of the statements returned by `readFunc`. -/
def binaryAst (name : String) (t : Wasm.IntType) (nl : Nat) (ws : List (Instr Loc)) :
    Module Loc :=
  [binTypeField .i32, binTypeField .i64,
   Convert.L (.func (Convert.ident (Convert.funcName 0))
     (some (Convert.ident (Convert.typeName (tyNum t)))) (some (treeSign t))
     (none, (List.range nl).map (fun j => (DStmt.decl (2 + j)).wax t) ++ ws)
     [Convert.stringAttr "export" name])]

end Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody
