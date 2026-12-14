module

public import Silmaril.Elf.CAbi.Header.Wire.Defs
public import Silmaril.Prelude.Header.Thms
import Silmaril.Proofs.Elf.CAbi.Header.Wire.Encoding
import Silmaril.Proofs.Elf.CAbi.Header.Wire.Probe

/-! Exact images and the distinct question of recognizing a file prefix. -/

@[expose] public section
namespace Silmaril.Elf.CAbi.Header.Shaped

variable {a b : Shaped} {f : Blob}

@[simp] theorem encode_length (h : Shaped) : h.encode.length = h.layout.size :=
  Proofs.Elf.CAbi.Header.Wire.encode_length h

theorem encode_injective (eq : a.encode = b.encode) : a = b :=
  Proofs.Elf.CAbi.Header.Wire.encode_injective eq

instance : Silmaril.Header.Faithful Shaped where
  injective {r s} e := encode_injective (congrArg (fun x : ByteArray => x.data.toList)
    ((Blob.valEq_iff_bytes_eq r s).mp (valEq_iff_canon_eq.mpr e)))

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

namespace Silmaril.Elf.CAbi.Header

theorem probeAt?_eq_some_iff (read : Nat → Option Byte) (fmt : Format) :
    probeAt? read = some fmt ↔ fmt.Matches read :=
  Proofs.Elf.CAbi.Header.Wire.probeAt?_eq_some_iff read fmt

/-- Missing bytes, bad magic and unknown class or data tags all fail closed. -/
theorem probeAt?_eq_none_iff (read : Nat → Option Byte) :
    probeAt? read = none ↔ ∀ fmt : Format, ¬fmt.Matches read := by
  simp only [← probeAt?_eq_some_iff]
  cases probeAt? read <;> simp

/-- No observation past the six-byte prefix can affect the answer. -/
theorem probeAt?_congr {a b : Nat → Option Byte} (eq : ∀ i, i < 6 → a i = b i) :
    probeAt? a = probeAt? b := by
  unfold probeAt? EI_CLASS EI_DATA
  rw [eq 0 (by decide), eq 1 (by decide), eq 2 (by decide), eq 3 (by decide), eq 4 (by decide), eq 5 (by decide)]

theorem probe?_of_valid_prefix {h : Shaped} {f : Blob} (hp : h.Prefix f) (hv : h.Valid) :
    ∃ fmt, probe? f.out = some fmt ∧ fmt.layout = h.layout ∧
      fmt.dataTag = h.fields.e_ident.ei_data ∧ fmt.size = h.fields.e_ehsize.toNat :=
  Proofs.Elf.CAbi.Header.Wire.probe?_of_valid_prefix hp hv

end Silmaril.Elf.CAbi.Header
