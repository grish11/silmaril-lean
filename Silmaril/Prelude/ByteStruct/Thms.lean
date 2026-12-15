module

public import Silmaril.Prelude.ByteStruct.Defs

/-! Decode a generated getter using the field's own byte codec. -/

@[expose] public section

namespace Silmaril.StructLayout.Getter

variable {S T : Type} {m : Mode} {L : Schema S m} {get : S → T}
  [Blob.Image T] [Representative T] [Blob.Bytes T] [Blob.Decoder (ByteStruct.codec T)]
  (g : Getter L get)

/-- Pass `()` for a static layout or the shape-determining state for a dynamic one. -/
def read? (x : m.Input S) (b : ByteArray) : Option T :=
  g.decode? x (ByteStruct.codec T) b

/-- Unspecified bytes outside the selected field cannot affect the result. -/
theorem read_valid {s : S} {b : ByteArray} (h : L.Valid s (Blob.ofBytes b)) :
    g.read? (m.input s) b = some (get s) :=
  g.decode_valid (ByteStruct.codec T) rfl h

theorem read_encode (s : S) : g.read? (m.input s) (L.encode s) = some (get s) :=
  g.read_valid (L.encode_valid s)

end Silmaril.StructLayout.Getter
