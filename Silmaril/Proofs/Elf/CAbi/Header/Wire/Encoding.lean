module

public import Silmaril.Elf.CAbi.Header.Wire.Defs
import Silmaril.Prelude.PackedNat.Bytes.Thms
import Silmaril.Prelude.Blob.Contents.Thms

namespace Silmaril.Proofs.Elf.CAbi.Header.Wire
open Silmaril.Elf.CAbi.Header Shaped

private theorem octets_length {n} (big) (x : BitVec n) :
    (octets big x).length = n / 8 := by
  cases big <;> simp [octets]

public theorem encode_length (h : Shaped) : h.encode.length = h.layout.size := by
  cases h <;> simp [encode, EIdent.toList, payload, body, octets_length, layout, Layout.size, headerSize]

private theorem octets_inj {n} (hn : n % 8 = 0) (big) (x y : BitVec n) :
    octets big x = octets big y ↔ x = y := by
  refine ⟨fun h => ?_, congrArg _⟩
  have he : (PackedNat.ofBitVec x).toListLE = (PackedNat.ofBitVec y).toListLE := by
    cases big <;> simpa [octets] using h
  exact congrArg PackedNat.toBitVec (PackedNat.toListLE_injective hn he)

private theorem split_slot {n} (big) (x y : BitVec n) (a b) :
    octets big x ++ a = octets big y ++ b ↔ octets big x = octets big y ∧ a = b :=
  ⟨fun h => List.append_inj h (by simp only [octets_length]), fun ⟨e, f⟩ => by rw [e, f]⟩

private theorem ident_inj {i j : EIdent}
    (h : i.toList.map UInt8.ofBitVec = j.toList.map UInt8.ofBitVec) : i = j := by
  have he := congrArg (List.map UInt8.toBitVec) h
  cases i; cases j
  simpa [EIdent.toList] using he

private theorem same_layout {a b : Shaped} (w : a.layout = b.layout)
    (i : a.fields.e_ident = b.fields.e_ident) (big) (p : a.payload big = b.payload big) :
    a = b := by
  cases a <;> cases b <;> cases w
  all_goals
    rename_i x y
    cases x; cases y
    simp only [payload, body, fields, List.append_assoc, split_slot,
      octets_inj (n := 16) rfl, octets_inj (n := 32) rfl, octets_inj (n := 64) rfl] at p
    simp only [fields] at i
    simp only [Shaped.elf32.injEq, Shaped.elf64.injEq, Elf32_Ehdr.mk.injEq, Elf64_Ehdr.mk.injEq]
    exact ⟨i, p⟩

public theorem encode_injective {a b : Shaped} (h : a.encode = b.encode) : a = b := by
  have len := congrArg List.length h
  rw [encode_length, encode_length] at len
  have w : a.layout = b.layout := by
    cases x : a.layout <;> cases y : b.layout <;> simp_all [Layout.size, headerSize]
  unfold encode at h
  obtain ⟨i, p⟩ := List.append_inj h (by simp [EIdent.toList])
  have eq := ident_inj i
  rw [eq] at p
  exact same_layout w eq _ p

public theorem prefix_iff {a : Shaped} {f : Blob} :
    a.Prefix f ↔ f.out.data.toList.take a.layout.size = a.encode := by
  unfold Prefix Blob.segment
  rw [show Blob.toBlob a = Blob.ofBytes a.bytes from rfl, Erased.out_mk]
  rw [show f.out = Blob.buffer f.out.data.toList from rfl, Blob.segment?_buffer]
  simp only [Span.Fits, Span.stop, Nat.zero_add, List.drop_zero]
  split
  · exact ⟨fun h => congrArg (fun x : ByteArray => x.data.toList) (Option.some.inj h),
      fun h => congrArg (some ∘ Blob.buffer) h⟩
  · rename_i short
    constructor
    · intro h; cases h
    · intro h
      have len := congrArg List.length h
      simp only [List.length_take, encode_length] at len
      omega

private theorem prefix_ident {a : Shaped} {f : Blob} (h : a.Prefix f) :
    f.out.data.toList.take 16 = a.fields.e_ident.toList.map UInt8.ofBitVec := by
  have len : 16 ≤ a.layout.size := by cases a.layout <;> decide
  have eq := congrArg (List.take 16) (prefix_iff.mp h)
  rw [List.take_take, Nat.min_eq_left len] at eq
  simpa [encode, EIdent.toList] using eq

public theorem recognized_unique {a b : Shaped} {f : Blob}
    (ha : a.Prefix f) (hb : b.Prefix f) (ra : a.Recognized) (rb : b.Recognized) :
    a = b := by
  have i := ident_inj ((prefix_ident ha).symm.trans (prefix_ident hb))
  have tags : a.layout.tag = b.layout.tag := ra.1.symm.trans (i ▸ rb.1)
  have w : a.layout = b.layout := by
    cases x : a.layout <;> cases y : b.layout <;>
      simp_all [Layout.tag, ELFCLASS32, ELFCLASS64]
  apply encode_injective
  rw [← prefix_iff.mp ha, ← prefix_iff.mp hb, w]

end Silmaril.Proofs.Elf.CAbi.Header.Wire
