module

public import Silmaril.Wasm.Wax.Full.Decompile.Convert.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.NumericDefs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.StructPair

open Silmaril.Wasm.Wax.Full.Decompile.Convert
open Binary.Decode.NumericGroups (Signature)

abbrev member := Convert.pairMember
abbrev pair := Convert.structPair

/-- Use the converter's names and numeric types, with unnamed parameters. -/
def numeric (s : Signature) (i : Nat) : RecType :=
  let ft : FuncType := ⟨s.params.map (fun t => L (none, numType t)), s.results.map numType⟩
  [L (ident (typeName i), ⟨.func ft, none, true, none, none⟩)]

/-- Positions count type definitions. The suffix starts two slots after the prefix. -/
def groups (pre post : List Signature) : List RecType :=
  pre.zipIdx.map (fun (s, i) => numeric s i) ++ pair pre.length ::
    (post.zipIdx (pre.length + 2)).map (fun (s, i) => numeric s i)

/-- The complete types-only AST, with synthetic locations. -/
def ast (pre post : List Signature) : Module Loc :=
  (groups pre post).map (fun r => L (.type_ r))

end Silmaril.Wasm.Wax.Full.Decompile.StructPair
