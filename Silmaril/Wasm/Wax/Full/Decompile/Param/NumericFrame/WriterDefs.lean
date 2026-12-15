module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.ByteDefs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.CanonicalDefs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.Names
public import Silmaril.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Frame.Wire

def names (F : Frame) := Binary.MultiFnFrame.nameContentBytes F.generatedNames true

/-- The name section payload includes the five bytes for the string "name". -/
def NamesFit (F : Frame) : Prop := (names F).length + 5 < 2 ^ 32

def named (F : Frame) (name : String) (code : List Wasm.Instr) :=
  canonical F name code ++ Binary.MultiFnFrame.nameSecBytes (names F)

/-- The default compiler includes the resolver's generated names. The bare
module writer has no name-section size requirement. -/
structure Written (F : Frame) (name : String) (code : List Wasm.Instr)
    (text : String) (out : Target.Output) : Prop where
  generated : out.metadata.names = F.generatedNames
  bare : Binary.moduleBytes out.payload = .ok ⟨(canonical F name code).toArray⟩
  write : NamesFit F → Binary.outputBytes out = .ok ⟨(named F name code).toArray⟩
  compile : NamesFit F → Pipeline.compile {} text.toUTF8 = .ok ⟨(named F name code).toArray⟩
  readback : NamesFit F →
    Wasm.Binary.Core.Decode.decodeModule ⟨(named F name code).toArray⟩ = .ok (F.core name code)

end Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Frame.Wire
