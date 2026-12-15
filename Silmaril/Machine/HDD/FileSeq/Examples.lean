module

import Silmaril.Machine.HDD.FileSeq.Thms

namespace Silmaril.Machine.HDD

private def left : File 2 := ⟨0, 3, .leaf (PackedNat.ofNatWrap 0xee002211), by decide⟩
private def skipped : File 1 := ⟨0, 0, .leaf (PackedNat.ofNatWrap 0xffff), by decide⟩
private def right : File 1 := ⟨0, 1, .leaf (PackedNat.ofNatWrap 0xff33), by decide⟩

private def joined := left.seq * skipped.seq * right.seq

example (t : Tree 3 2) : Blob.HasLen t 32 := inferInstance
example {p h : Nat} (t : Tree p h) : Blob.HasLen t (capacity p h) := inferInstance
example : Blob.CoeAgrees (File 2) := inferInstance
example : Blob.PreservesMul FileSeq := inferInstance
example : Blob.PreservesEmpty FileSeq := inferInstance
example : Blob.byteLength left.root.asFile = 4 := rfl
example : (left.root.asFile.segment? ⟨3, 1⟩).map KBytes.toList = some [0xee] := by decide +kernel
example : left.segment? ⟨3, 1⟩ = none := rfl
example : Blob.byteLength joined = 4 := rfl
example : Blob.bytes joined = Blob.buffer [0x11, 0x22, 0, 0x33] := by decide +kernel
example : (joined.segment? ⟨2, 2⟩).map KBytes.toList = some [0, 0x33] := by decide +kernel
example : joined.segment? ⟨4, 0⟩ = some KBytes.empty := rfl
example : joined.segment? ⟨5, 0⟩ = none := rfl
example : joined.segment? ⟨3, 2⟩ = none := rfl
example : True := by
  fail_if_success have : Append (Tree 2 8) := inferInstance
  trivial

-- No evaluation of the full bytes, including in the kernel.
private def huge : File 12 := ⟨28, 2 ^ 40, .zero, by decide⟩
private def seam := huge.seq ++ right.seq
example : Blob.byteLength seam = 2 ^ 40 + 1 := rfl
example : (seam.segment? ⟨2 ^ 40 - 1, 2⟩).map KBytes.toList = some [0, 0x33] := by decide +kernel

end Silmaril.Machine.HDD
