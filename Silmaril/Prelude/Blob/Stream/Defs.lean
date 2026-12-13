module

public import Silmaril.Prelude.Stream.Finite.Bytes.Thms
public import Silmaril.Prelude.Blob.Contents.Thms

/-! Only the byte-aligned finite prefix has an EOF in bytes. -/

@[expose] public section
namespace Silmaril.Streams

instance : Blob.Image ByteAligned := Blob.imageOfBytes (Blob.buffer ∘ ByteAligned.toBytes)
instance : Blob.Bytes ByteAligned := Blob.Bytes.ofFn (Blob.buffer ∘ ByteAligned.toBytes)
instance : Blob.DynSized ByteAligned :=
  Blob.DynSized.withLength ByteAligned.byteLength ByteAligned.length_toBytes

end Silmaril.Streams
