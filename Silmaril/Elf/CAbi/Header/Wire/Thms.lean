module

public import Silmaril.Elf.CAbi.Header.Wire.Defs
public import Silmaril.Prelude.Header.Thms
import Silmaril.Proofs.Elf.CAbi.Header.Wire.Encoding

/-! Exact images and the distinct question of recognizing a file prefix. -/

@[expose] public section
namespace Silmaril.Elf.CAbi.Header.Shaped

variable {a b : Shaped} {f : Blob}

@[simp] theorem encode_length (h : Shaped) : h.encode.length = h.layout.size :=
  Proofs.Elf.CAbi.Header.Wire.encode_length h

theorem encode_injective (eq : a.encode = b.encode) : a = b :=
  Proofs.Elf.CAbi.Header.Wire.encode_injective eq

instance : Silmaril.Header.Faithful Shaped where
  injective e := encode_injective (congrArg (fun x : ByteArray => x.data.toList) (Erased.mk_inj.mp e))

instance : Blob.DynSized Shaped := Blob.DynSized.withLength (·.layout.size) encode_length

theorem prefix_iff : a.Prefix f ↔ f.out.data.toList.take a.layout.size = a.encode :=
  Proofs.Elf.CAbi.Header.Wire.prefix_iff

theorem prefix_unique_layout (ha : a.Prefix f) (hb : b.Prefix f) (w : a.layout = b.layout) :
    a = b := by
  apply encode_injective
  rw [← prefix_iff.mp ha, ← prefix_iff.mp hb, w]

theorem recognized_unique (ha : a.Prefix f) (hb : b.Prefix f)
    (ra : a.Recognized) (rb : b.Recognized) : a = b :=
  Proofs.Elf.CAbi.Header.Wire.recognized_unique ha hb ra rb

theorem valid_unique (ha : a.Prefix f) (hb : b.Prefix f) (va : a.Valid) (vb : b.Valid) :
    a = b := recognized_unique ha hb va.1 vb.1

theorem LinuxX86_64SysV.recognized (h : a.LinuxX86_64SysV) : a.Recognized :=
  ⟨h.1.symm ▸ h.2.1, .inl h.2.2.1⟩

theorem LinuxX86_64SysV.classDataVersion (h : a.LinuxX86_64SysV) (v : a.Valid) :
    HasClassDataVersion a.fields := ⟨h.2.1, h.2.2.1, v.2.2.1, v.2.2.2.1⟩

theorem LinuxX86_64SysV.not_gnu (h : a.LinuxX86_64SysV) : ¬HasLinuxAbi a.fields :=
  fun g => (by decide : ELFOSABI_SYSV ≠ ELFOSABI_LINUX) (h.2.2.2.2.1.symm.trans g.1)

end Silmaril.Elf.CAbi.Header.Shaped
