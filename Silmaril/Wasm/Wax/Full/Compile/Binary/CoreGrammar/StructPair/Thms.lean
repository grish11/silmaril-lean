module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.CoreGrammar.StructPair.Defs
public import Silmaril.Wasm.Binary.Core.Modules
public import Silmaril.Wasm.Validation.Modules
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.CoreGrammar.StructPair.Grammar
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.CoreGrammar.StructPair.Validity

public section

namespace Silmaril.Wasm.Wax.Full.Binary.Decode.NumericGroups

/-- The ordinary file derives the exact types-only Core module under Core 3.0 forms. -/
theorem core_grammar (pre post : List Signature) (hs : payloadBound pre post < 2 ^ 32) :
    Wasm.Binary.Core.Module Wasm.Binary.Core.Forms.all
      (typesBytes pre post).data.toList (coreModule pre post hs) :=
  Proofs.Wasm.Wax.Full.Compile.Binary.CoreGrammar.StructPair.core_grammar pre post hs

/-- The pair's forward and backward references are bound by the same group.
The Core module type has no imports or exports. -/
theorem core_valid (pre post : List Signature) (hs : payloadBound pre post < 2 ^ 32) :
    Wasm.Validation.ModuleOk (coreModule pre post hs) ⟨[], []⟩ :=
  Proofs.Wasm.Wax.Full.Compile.Binary.CoreGrammar.StructPair.core_valid pre post hs

end Silmaril.Wasm.Wax.Full.Binary.Decode.NumericGroups
