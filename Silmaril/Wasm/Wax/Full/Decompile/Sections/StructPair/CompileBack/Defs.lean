module

public import Silmaril.Wasm.Wax.Full.Decompile.Sections.StructPair.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.CoreGrammar.StructPair.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Pipeline.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.StructPair.CompileBack

open Binary.Decode.NumericGroups

/-- The validated payload is anonymous. All retained metadata is in the name maps. -/
def output (pre post : List Signature) (names : Target.Names) : Target.Output :=
  { payload := typesModule pre post, metadata := { names } }

/-- The actual production stages. Only the AST comparison resets source locations. -/
structure Stages (pre post : List Signature) (hs : payloadBound pre post < 2 ^ 32)
    (s : String) (p : Module Loc) (names : Target.Names) : Prop where
  decompile : Convert.decompileBytes (typesBytes pre post) = .ok (ast pre post)
  render : Render.render (ast pre post) = .ok s
  parse : parseString s = .ok p
  located : relocModule Loc.dummy p = ast pre post
  front : frontEnd {} s.toUTF8 = .ok p
  validated : Pipeline.toOutput {} p = .ok (output pre post names)
  named : names.types ≠ []
  compile : Pipeline.compile {} s.toUTF8 =
    (Binary.outputBytes (output pre post names)).mapError Pipeline.Error.encode
  plain : Binary.moduleBytes (output pre post names).payload = .ok (typesBytes pre post)
  core : RoundTrip.compileCore p = .ok (coreModule pre post hs)

end Silmaril.Wasm.Wax.Full.Decompile.StructPair.CompileBack
