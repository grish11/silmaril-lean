module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.CallDefs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncExports.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody

open Wasm.Validation

/-- An explicit type slot need not be determined by the result width. -/
def Frame.fieldAt (F : Frame) (j i : Nat) (name : String) (ws : List (Instr Loc)) :=
  Convert.L (.func (Convert.ident (Convert.funcName i))
    (some (Convert.ident (Convert.typeName j))) (some (sigFuncType (F.sig F.result)))
    (none, declsOf (F.params F.result).length (F.locals.map Wasm.NumType.int) ++ ws)
    [Convert.stringAttr "export" name] : ModuleField Loc)

/-- A frame with its folded Core body and the corresponding WAX statements. -/
structure Member where
  frame : Frame
  terms : List Fold.Term
  stmts : List (Instr Loc)

def Member.sig (a : Member) := a.frame.sig a.frame.result

def Member.func (a : Member) (i : Nat) : Wasm.Func :=
  { a.frame.func (Fold.flattenList a.terms) with type := ⟨Convert.idx i⟩ }

abbrev Family := List (String × Member)

namespace Family

def table (fs : Family) := fs.map fun p => p.2.frame

def sigs (fs : Family) := fs.map fun p => p.2.sig

/-- Type, function and export positions coincide. Equal signatures retain separate slots. -/
def core (fs : Family) : Wasm.Module :=
  { types := fs.sigs.map sigRec
    funcs := fs.zipIdx.map fun (p, i) => p.2.func i
    exports := FuncExports.ordered fs }

def context (fs : Family) : Context :=
  let ds := fs.sigs.map sigDef
  moduleCtx fs.core (moduleCtx' fs.core ds [] ds) [] [] [] [] []

def entry (fs : Family) (a : Member) := a.frame.entryAt fs.context

def Typed (fs : Family) : Prop :=
  ∀ p ∈ fs, Body (fs.entry p.2) (.int p.2.frame.result) p.2.terms p.2.stmts

def ast (fs : Family) : Module Loc :=
  fs.zipIdx.map (fun (p, i) => sigTypeField i p.2.sig) ++
    fs.zipIdx.map fun (p, i) => p.2.frame.fieldAt i i p.1 p.2.stmts

end Family
end Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody
