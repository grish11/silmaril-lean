module

public import Silmaril.Elf.CAbi.Parsing.Defs
public import Silmaril.Prelude.ByteVec.Thms

public section

namespace Silmaril.Proofs.Elf.CAbi.Parsing

open Silmaril Silmaril.Elf.CAbi.Parsing Decoder

variable {α : Type}

theorem exactVec_eq_exactList (d : Decoder α) {n : Nat} (input : ByteVec n) :
    d.exactVec input = d.exactList input.toListLE := by
  unfold exactVec exactList
  by_cases h : n = d.width
  · subst n
    simp [ByteVec.toListLE_length, ByteVec.ofListLE_toListLE, ByteVec.castWidth]
  · rw [dite_eq_right h, dite_eq_right (by simpa [ByteVec.toListLE_length] using h)]
    simp [ByteVec.toListLE_length]

theorem exactByteArray_eq_exactList (d : Decoder α) (input : ByteArray) :
    d.exactByteArray input = d.exactList input.data.toList := by
  by_cases h : input.size = d.width
  · have hList : input.data.toList.length = d.width := by simpa using h
    simp [exactByteArray, exactList, h, hList, ByteVec.ofByteArray]
  · simp [exactByteArray, exactList, h]

theorem decodePrefixList_remainder (d : Decoder α) {input : List UInt8}
    {value : α} {rest : List UInt8}
    (h : d.decodePrefixList input = .ok (value, rest)) :
    rest = input.drop d.width ∧ rest.length + d.width = input.length := by
  unfold decodePrefixList at h
  split at h
  · rename_i fits
    dsimp only at h
    split at h
    · cases h
      simp only [List.length_drop, true_and]
      omega
    · contradiction
  · contradiction

theorem decodePrefixVec_eq_decodePrefixList (d : Decoder α) {n : Nat} (input : ByteVec n) :
    (d.decodePrefixVec input).map (fun (value, rest) => (value, rest.toListLE)) =
      d.decodePrefixList input.toListLE := by
  by_cases h : d.width ≤ n
  · have hList : d.width ≤ input.toListLE.length := by simpa [ByteVec.toListLE_length] using h
    unfold decodePrefixVec decodePrefixList
    rw [dite_eq_left h, dite_eq_left hList]
    dsimp only
    have headEq : input.slice ⟨0, d.width⟩ (by simpa [Span.Relative.Fits] using h) =
        ByteVec.ofListLE (input.toListLE.take d.width)
          (by rw [List.length_take, Nat.min_eq_left hList]) := by
      apply BitVec.eq_of_toNat_eq
      rw [ByteVec.ofListLE_toNat, ← ByteVec.ofListLE_toListLE (input.slice ⟨0, d.width⟩ _),
        ByteVec.ofListLE_toNat, ByteVec.slice_toListLE, List.drop_zero]
    rw [headEq]
    cases d.decode (ByteVec.ofListLE (input.toListLE.take d.width)
      (by rw [List.length_take, Nat.min_eq_left hList])) with
    | none => rfl
    | some value =>
      simp [Except.map, ByteVec.slice_toListLE, List.take_of_length_le, ByteVec.toListLE_length]
  · simp [decodePrefixVec, decodePrefixList, h, ByteVec.toListLE_length, Except.map]

theorem readMemory_eq_ok_iff (d : Decoder α) (memory : Process.Memory) (address : Nat)
    (value : α) (consumed : Nat) :
    d.readMemory memory address = .ok (value, consumed) ↔
      consumed = d.width ∧ ∃ bytes, memory.readBytes address d.width = some bytes ∧
        d.exactList (bytes.map UInt8.ofBitVec) = .ok value := by
  unfold readMemory
  cases read : memory.readBytes address d.width with
  | none => simp
  | some bytes =>
    cases decoded : d.exactList (bytes.map UInt8.ofBitVec) with
    | error err => simp [decoded]
    | ok result => simp [decoded, eq_comm, and_comm]

end Silmaril.Proofs.Elf.CAbi.Parsing
