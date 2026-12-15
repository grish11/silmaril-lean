module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.MultiFnFrame

public section

namespace Silmaril.Wasm.Wax.Full.Binary.MultiFnFrame

/-- The writer and the Core encoder take the same byte list from a UTF-8 export. -/
theorem byteArray_toList (b : ByteArray) : b.toList = b.data.toList :=
  Proofs.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.byteArray_toList b

end Silmaril.Wasm.Wax.Full.Binary.MultiFnFrame
