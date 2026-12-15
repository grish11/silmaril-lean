module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Validate.Thms
public import Silmaril.Wasm.Wax.Full.Pipeline.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Frame

/-- A single production path from binary input through validated compiler output. -/
structure FromBytes (b : ByteArray) (m : Wasm.Module) (ast : Module Loc)
    (text : String) (p : Module Loc) (out : Target.Output) : Prop where
  decode : Wasm.Binary.Core.Decode.decodeModule b = .ok m
  input : ∃ v, Input.ofBytes b = .ok v ∧ v.module = m
  valid : Wasm.Validation.ModuleValid m
  decompile : Convert.decompileBytes b = .ok ast
  render : Render.render ast = .ok text
  parse : parseString text = .ok p
  utf8 : parseBytes text.toUTF8 = .ok p
  relocate : relocModule Loc.dummy p = ast
  output : Pipeline.toOutput {} p = .ok out
  project : Bridge.toCoreModule out.payload = .ok (m, { tableInit := [] })
  certified : (Bridge.validateCore? out.payload).isSome
  compile : RoundTrip.compileCore p = .ok m

end Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Frame
