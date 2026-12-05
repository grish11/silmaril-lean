module

public import Silmaril.Elf.CAbi.Parsing.Defs
import Silmaril.Proofs.Elf.CAbi.Parsing.Adapters

/-! # Laws for fixed-width C ABI byte readers -/

@[expose] public section

namespace Silmaril.Elf.CAbi.Parsing.Decoder

open Silmaril

theorem exactList_error_tooShort {α : Type} (d : Decoder α) {input : List UInt8}
    (h : input.length < d.width) : exactList d input = .error (.tooShort input.length d.width) := by
  simp [exactList, h, Nat.ne_of_lt h]

theorem exactList_error_tooLong {α : Type} (d : Decoder α) {input : List UInt8}
    (h : d.width < input.length) : exactList d input = .error (.tooLong input.length d.width) := by
  simp [exactList, Nat.ne_of_gt h, show d.width ≤ input.length by omega]

theorem exactList_apply {α : Type} (d : Decoder α) {input : List UInt8}
    (h : input.length = d.width) : exactList d input = apply d (ByteVec.ofListLE input h) := by
  simp [exactList, h]

theorem exactByteArray_apply {α : Type} (d : Decoder α) {input : ByteArray}
    (h : input.size = d.width) : exactByteArray d input =
      apply d (ByteVec.ofByteArray d.width input h) := by
  simp [exactByteArray, h]

theorem exactPacked_apply {α : Type} (d : Decoder α) {input : PackedBytes}
    (h : input.byteLength = d.width) : exactPacked d input =
      apply d (ByteVec.castWidth h input.value) := by
  have h' : input.1 = d.width := h
  unfold exactPacked exactVec
  split
  · rename_i heq
    have : heq = h' := Subsingleton.elim _ _
    subst this
    rfl
  · contradiction

theorem exactVec_apply {α : Type} (d : Decoder α) {n : Nat} (input : ByteVec n)
    (h : n = d.width) : exactVec d input = apply d (ByteVec.castWidth h input) := by
  simp [exactVec, h]

theorem exactVec_eq_exactList {α : Type} (d : Decoder α) {n : Nat} (input : ByteVec n) :
    d.exactVec input = d.exactList input.toListLE :=
  Proofs.Elf.CAbi.Parsing.exactVec_eq_exactList d input

theorem exactByteArray_eq_exactList {α : Type} (d : Decoder α) (input : ByteArray) :
    d.exactByteArray input = d.exactList input.data.toList :=
  Proofs.Elf.CAbi.Parsing.exactByteArray_eq_exactList d input

theorem decodePrefixList_remainder {α : Type} (d : Decoder α) {input : List UInt8}
    {value : α} {rest : List UInt8}
    (h : d.decodePrefixList input = .ok (value, rest)) :
    rest = input.drop d.width ∧ rest.length + d.width = input.length :=
  Proofs.Elf.CAbi.Parsing.decodePrefixList_remainder d h

theorem decodePrefixVec_eq_decodePrefixList {α : Type} (d : Decoder α) {n : Nat}
    (input : ByteVec n) :
    (d.decodePrefixVec input).map (fun (value, rest) => (value, rest.toListLE)) =
      d.decodePrefixList input.toListLE :=
  Proofs.Elf.CAbi.Parsing.decodePrefixVec_eq_decodePrefixList d input

theorem readMemory_consumes {α : Type} (d : Decoder α)
    {memory : Silmaril.Process.Memory} {address : Nat} {value : α} {consumed : Nat}
    (h : readMemory d memory address = .ok (value, consumed)) : consumed = d.width := by
  unfold readMemory at h
  cases read : memory.readBytes address d.width with
  | none => simp [read] at h
  | some bytes =>
    cases result : exactList d (bytes.map UInt8.ofBitVec) with
    | error error => simp [read, result] at h
    | ok decoded =>
      simp [read, result] at h
      exact h.2.symm

theorem readMemory_eq_ok_iff {α : Type} (d : Decoder α) (memory : Silmaril.Process.Memory)
    (address : Nat) (value : α) (consumed : Nat) :
    d.readMemory memory address = .ok (value, consumed) ↔
      consumed = d.width ∧ ∃ bytes, memory.readBytes address d.width = some bytes ∧
        d.exactList (bytes.map UInt8.ofBitVec) = .ok value :=
  Proofs.Elf.CAbi.Parsing.readMemory_eq_ok_iff d memory address value consumed

end Silmaril.Elf.CAbi.Parsing.Decoder
