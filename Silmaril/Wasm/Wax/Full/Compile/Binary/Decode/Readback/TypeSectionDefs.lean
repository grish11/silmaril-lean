module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Sections.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Binary.Decode

/-- Section 1 as framed by the writer. The payload starts after the id and the
unsigned LEB128 encoding of its byte length. -/
def rawTypeSection (off : Nat) (p : List UInt8) : RawSection :=
  ⟨1, off, off + 1 + (uleb p.length).length, p⟩

end Silmaril.Wasm.Wax.Full.Binary.Decode
