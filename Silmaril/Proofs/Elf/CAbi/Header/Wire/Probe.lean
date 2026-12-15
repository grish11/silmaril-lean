module

public import Silmaril.Elf.CAbi.Header.Wire.Defs
import Silmaril.Proofs.Elf.CAbi.Header.Wire.Encoding

namespace Silmaril.Proofs.Elf.CAbi.Header.Wire

open Silmaril.Elf.CAbi.Header

public theorem probeAt?_eq_some_iff (read : Nat → Option Byte) (fmt : Format) :
    probeAt? read = some fmt ↔ fmt.Matches read := by
  rcases fmt with ⟨layout, order⟩
  cases layout <;> cases order <;>
    simp [probeAt?, Format.Matches, guard, Option.bind_eq_some_iff, Layout.tag, Format.dataTag,
      ELFCLASS32, ELFCLASS64, ELFDATA2LSB, ELFDATA2MSB] <;> grind

public theorem probe?_of_valid_prefix {h : Shaped} {f : Blob}
    (hp : h.Prefix f) (hv : h.Valid) :
    ∃ fmt, probe? f.out = some fmt ∧ fmt.layout = h.layout ∧
      fmt.dataTag = h.fields.e_ident.ei_data ∧ fmt.size = h.fields.e_ehsize.toNat := by
  have get (i : Nat) (hi : i < 6) :
      byteAt f.out i = h.fields.e_ident.toList[i]? := by
    have bound : i < h.layout.size := by cases h.layout <;> simp [Layout.size, headerSize] <;> omega
    have eq := congrArg (fun xs : List UInt8 => xs[i]?) (prefix_iff.mp hp)
    rw [List.getElem?_take_of_lt bound, Shaped.encode, List.getElem?_append_left] at eq
    · rw [List.getElem?_map] at eq
      unfold byteAt
      change (f.out.data[i]?).map UInt8.toBitVec = _
      rw [← Array.getElem?_toList, eq]
      cases h.fields.e_ident.toList[i]? <;> rfl
    · simp [EIdent.toList]; omega
  obtain ⟨⟨hc, hd⟩, hm, _, _, hs⟩ := hv
  have choose : ∃ ord, (Format.mk h.layout ord).dataTag = h.fields.e_ident.ei_data :=
    hd.elim (fun e => ⟨.little, e.symm⟩) (fun e => ⟨.big, e.symm⟩)
  obtain ⟨ord, ho⟩ := choose
  refine ⟨⟨h.layout, ord⟩, (probeAt?_eq_some_iff _ _).mpr ?_, rfl, ho, hs.symm⟩
  simp [Format.Matches, EI_CLASS, EI_DATA, get, EIdent.toList, ho, hc, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]

end Silmaril.Proofs.Elf.CAbi.Header.Wire
