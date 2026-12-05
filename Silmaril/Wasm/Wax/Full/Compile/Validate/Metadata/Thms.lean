module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Metadata.Defs

public section

/-! # Metadata checks are independent of validity -/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- Metadata never changes the validity verdict. -/
theorem checkOutput_validity_metadata (o : Output) (md : Metadata) (cd : Bool) :
    (checkOutput { o with metadata := md } cd).validity = (checkOutput o cd).validity := rfl

/-- Neither do encoding choices. -/
theorem checkOutput_validity_encoding (o : Output) (e : Encoding) (cd : Bool) :
    (checkOutput { o with encoding := e } cd).validity = (checkOutput o cd).validity := rfl

end Silmaril.Wasm.Wax.Full.Validate
