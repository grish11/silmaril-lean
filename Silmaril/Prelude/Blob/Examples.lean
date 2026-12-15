module

import Silmaril.Prelude.Blob.Thms
meta import Silmaril.Prelude.Blob.Defs

/-! A disk sector and a buffer in another representation. Neither depends on
the other or needs to implement equality on the whole carrier. -/

namespace Silmaril.BlobExamples

structure Sector where
  address : Nat
  contents : ByteArray

structure Buffer where
  data : List UInt8

local instance : Blob.Image Sector := Blob.imageOfBytes Sector.contents
local instance : Blob.Bytes Sector := Blob.Bytes.ofFn Sector.contents

def Buffer.contents (b : Buffer) : ByteArray := ⟨b.data.toArray⟩
local instance : Blob.Image Buffer := Blob.imageOfBytes Buffer.contents
local instance : Blob.Bytes Buffer := Blob.Bytes.ofFn Buffer.contents

example : Blob.Canon Sector := inferInstance
example (b : ByteArray) : Blob.ValEq b (Blob.ofBytes b) := valEq_iff_canon_eq.2 rfl
example (s : Sector) (b : Buffer) : Blob.ValEq s b ↔ s.contents = b.contents :=
  Blob.valEq_iff_bytes_eq s b

private def sector : Sector := ⟨42, ⟨#[5, 6, 7]⟩⟩

example : Blob.ReadBoth (Blob.segment ⟨1, 2⟩) sector (Buffer.mk [6, 7]) :=
  (Blob.readBoth_segment_iff _ _ _).2 (by decide)

example : Blob.segment? ⟨3, 0⟩ sector.contents = some ByteArray.empty := by decide
example : Blob.segment? ⟨4, 0⟩ sector.contents = none := by decide
example : Blob.segment? ⟨2, 2⟩ sector.contents = none := by decide

-- Also exercise the compiled extractor with the executable dictionary.
#guard (Blob.segment? ⟨1, 2⟩ (Blob.bytes sector)).map ByteArray.size == some 2

end Silmaril.BlobExamples
