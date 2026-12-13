module

import Silmaril.Machine.Memory.Blob.Thms
import Silmaril.Machine.HDD.Blob.Thms
import Silmaril.Machine.Page.Blob.Defs
import Silmaril.Prelude.Blob.Carriers.Thms
import Silmaril.Prelude.Blob.Facts.Thms
import Silmaril.Semantics.Page.Blob.Thms
import Silmaril.Formats.Sqlite.File.View.Blob.Defs

/-! Cross-carrier inference and small observations of large sources. -/

namespace Silmaril.Machine

example : BlobLike KBytes := inferInstance
example : BlobLike? KLBytes := inferInstance
example : Blob.Bytes KWBytes := inferInstance
example : Blob.Bytes (Vector UInt8 3) := inferInstance
example : Blob.Bytes (Array UInt8) := inferInstance
example : Blob.Bytes (HDD.Sector 9) := inferInstance
example : Blob.Bytes Packed4096 := inferInstance
example : True := by
  fail_if_success have : Blob.Image (PackedNat 9) := inferInstance
  trivial
example : Blob.NoUninit (Page.Page 12) := inferInstance
example : Blob.ConstantPadding (KBytesPage 4096) := inferInstance
example : Blob.Pod (ByteVec 2 × UInt16) := inferInstance
example : Blob.Pod (KBytesN 16 × Packed4096) := inferInstance
example : Image.Agrees Blob (TBytes Bool 5) := inferInstance
example (a : KBytesN 32) : Blob.HasLen a 32 := inferInstance
example (a : Semantics.Page.Array 2 (Page.Page 12)) : Blob.HasLen a 8192 := inferInstance
example (a b : KBytes) : Blob.Appends a b (a ++ b) :=
  (Blob.appends_iff _ _ _).mpr (KBytes.toBlob_append a b)

-- Invalid cache and ignored high digits. The byte-equivalence specification still applies.
private def raw : KBytes := .node 99 (.leaf 1 0x107) (.leaf 1 0)
example : Blob.byteLength raw = 2 := rfl
example : Blob.ValEq raw (#[7, 0] : Array UInt8) :=
  (Blob.valEq_iff_bytes_eq _ _).mpr (by decide +kernel)

private def disk : HDD.File 2 := ⟨0, 3, .leaf (PackedNat.ofNatWrap 0xee002211), by decide⟩
example : Blob.ValEq disk (KBytes.leaf 3 0x2211) :=
  (Blob.valEq_iff_bytes_eq _ _).mpr (by decide +kernel)
example : disk.segment? ⟨2, 2⟩ = none := rfl
example : disk.segment? ⟨3, 0⟩ = some KBytes.empty := rfl
example : disk.segment? ⟨4, 0⟩ = none := rfl

private def huge : HDD.File 12 := ⟨28, 2 ^ 40, .zero, by decide⟩
example : Blob.byteLength huge = 2 ^ 40 := rfl
example : Blob.ReadBoth (Blob.segment ⟨2 ^ 40 - 2, 2⟩) huge (.leaf 2 0 : KBytes) :=
  HDD.File.readBoth_segment (by
    simp [HDD.File.segment?, Span.Fits, Span.stop, huge, HDD.File.readRange, HDD.Tree.readRange,
      HDD.capacity])

private def bigPage : Page.Page 40 := .uniform 9
example : Blob.ReadBoth (Blob.segment ⟨100, 1⟩) bigPage (Blob.buffer [9]) :=
  Blob.Window.readBoth_of_canonImage (Page.blobWindow_image bigPage) (by decide +kernel)

private def mem := Memory.ofReader fun a => if a = 10 then some 7 else none
example : Blob.CanonImage (mem.blobWindow ⟨10, 1⟩) (Blob.ofBytes (Blob.buffer [7])) :=
  Memory.canonImage_of_read rfl
example (b : Blob) : ¬Blob.IsImage (mem.toExtension.observe ⟨10, 2⟩) b := by
  rw [Memory.observe_iff, show mem.readPacked? ⟨10, 2⟩ = none from rfl]
  simp
example : Blob.IsImage (mem.blobWindow ⟨10, 2⟩) (Blob.ofBytes (Blob.buffer [7, 99])) :=
  Blob.Window.fill _ (fun _ => 99)

end Silmaril.Machine
