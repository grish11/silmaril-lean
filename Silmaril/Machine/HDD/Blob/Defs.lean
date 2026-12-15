module

public import Silmaril.Machine.HDD.Thms
public import Silmaril.Prelude.Blob.Packed.Defs
public import Silmaril.Prelude.Blob.Stream.Defs
public import Silmaril.Prelude.Blob.Window.Thms

/-! # Physical disk capacity and logical file bytes -/

@[expose] public section
namespace Silmaril.Machine.HDD

variable {p h : Nat}

instance : Blob.Image (Tree p h) := Blob.imageOfBytes fun (t : Tree p h) => Blob.buffer t.toList
instance : Blob.Bytes (Tree p h) := Blob.Bytes.ofFn fun (t : Tree p h) => Blob.buffer t.toList
instance : Blob.Sized (Tree p h) := Blob.Sized.ofBytes (capacity p h) Tree.length_toList

namespace File

/-- Explicit export visits the logical prefix only, even when capacity far exceeds EOF. -/
def toByteArray (f : File p) : ByteArray := (f.readRange 0 f.byteLength).toByteArray

/-- The finite byte source has no observations past EOF, even if backing exists. -/
instance : PageRead.Extent (File p) := ⟨File.byteLength⟩
instance : PageRead.ByteSource (File p) :=
  ⟨fun f i => if i < f.byteLength then some (f.readByte i) else none⟩

instance : Blob.Image (File p) := Blob.imageOfBytes toByteArray
instance : Blob.Bytes (File p) := Blob.Bytes.ofFn toByteArray

/-- Checked, zero-based logical range. Sparse zeros remain packed. -/
def segment? (f : File p) (s : Span) : Option KBytes :=
  if s.Fits f.byteLength then some (f.readRange s.start s.length) else none

end File
end Silmaril.Machine.HDD
