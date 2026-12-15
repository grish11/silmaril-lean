module

public import Silmaril.Prelude.CEnum.Flags
import all Init.Data.Nat.Power2.Basic

public section
namespace Silmaril.Proofs.CEnum

open Silmaril.CFlags CFlags.Set

universe u
variable {T : Type u} [Silmaril.CEnum T] [CFlags T]

private theorem maskList_bit (ts : List (Silmaril.CEnum.Tag T)) (i : Nat) (hi : i < width T) :
    (maskList ts)[i] = true ↔ ∃ t ∈ ts, (mask t)[i] = true := by
  induction ts with
  | nil => simp [maskList]
  | cons a ts ih =>
    change (mask a ||| maskList ts)[i] = true ↔ _
    simp [ih]

private theorem mask_bit_unique (t : Silmaril.CEnum.Tag T) {i j : Nat}
    {hi : i < width T} {hj : j < width T}
    (h : (mask t)[i] = true) (k : (mask t)[j] = true) : i = j := by
  obtain ⟨p, hp⟩ := single t
  simp only [BitVec.getElem_eq_testBit_toNat, mask, hp, Nat.testBit_two_pow,
    decide_eq_true_eq] at h k
  exact h.symm.trans k

private theorem contains_iff (s : Set T) (t : Silmaril.CEnum.Tag T) {i : Nat}
    {hi : i < width T} (h : (mask t)[i] = true) :
    s.contains t = true ↔ s.toBits[i] = true := by
  simp only [contains, beq_iff_eq]
  constructor
  · intro eq
    simpa [h] using congrArg (fun b : BitVec (width T) => b[i]) eq
  · intro bit
    apply BitVec.eq_of_getElem_eq
    intro j hj
    cases k : (mask t)[j] with
    | false => simp [k]
    | true =>
      have : i = j := mask_bit_unique t h k
      subst j
      simp [bit, h]

private theorem mask_has_bit (t : Silmaril.CEnum.Tag T) :
    ∃ i, ∃ hi : i < width T, (mask t)[i] = true := by
  obtain ⟨p, hp⟩ := single t
  have h := (mask t).isLt
  rw [mask, hp, Nat.pow_lt_pow_iff_right (by decide)] at h
  exact ⟨p, h, by simp [BitVec.getElem_eq_testBit_toNat, mask, hp]⟩

private theorem mask_injective : Function.Injective (mask (T := T)) := by
  intro a b h
  apply Silmaril.CEnum.encode_injective
  simpa only [mask, word_bits] using congrArg word h

private theorem tag_unique {t r : Silmaril.CEnum.Tag T} {i : Nat} {hi : i < width T}
    (ht : (mask t)[i] = true) (hr : (mask r)[i] = true) : t = r := by
  apply mask_injective
  apply BitVec.eq_of_getElem_eq
  intro j hj
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun h => by simpa only [← mask_bit_unique t ht h] using hr,
    fun h => by simpa only [← mask_bit_unique r hr h] using ht⟩

theorem contains_ofList (ts : List (Silmaril.CEnum.Tag T)) (t : Silmaril.CEnum.Tag T) :
    (ofList ts).contains t = true ↔ t ∈ ts := by
  obtain ⟨i, hi, ht⟩ := mask_has_bit t
  rw [contains_iff _ t ht]
  simp only [ofList, toBits, ofBits, bits_word, maskList_bit]
  exact ⟨fun ⟨r, mem, hr⟩ => tag_unique hr ht ▸ mem, fun mem => ⟨t, mem, ht⟩⟩

theorem ofList_toList (s : Set T) : ofList s.toList = s.known := by
  apply congrArg ofBits
  apply BitVec.eq_of_getElem_eq
  intro i hi
  apply Bool.eq_iff_iff.mpr
  simp only [knownMask, BitVec.getElem_and, Bool.and_eq_true, maskList_bit, toList, List.mem_filter]
  constructor
  · rintro ⟨t, ⟨mem, yes⟩, ht⟩
    exact ⟨(contains_iff s t ht).mp yes, t, mem, ht⟩
  · rintro ⟨bit, t, mem, ht⟩
    exact ⟨t, ⟨mem, (contains_iff s t ht).mpr bit⟩, ht⟩

private theorem mask_known (t : Silmaril.CEnum.Tag T) {i : Nat} {hi : i < width T}
    (h : (mask t)[i] = true) : (knownMask T)[i] = true :=
  (maskList_bit tags i hi).mpr ⟨t, complete t, h⟩

theorem unknown_insert (s : Set T) (t : Silmaril.CEnum.Tag T) :
    (s.insert t).unknown = s.unknown := by
  apply congrArg ofBits
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [Set.insert, toBits, ofBits, bits_word, BitVec.getElem_and,
    BitVec.getElem_not, BitVec.getElem_or]
  cases h : (mask t)[i] with
  | false => simp
  | true => simp [mask_known t h]

theorem unknown_erase (s : Set T) (t : Silmaril.CEnum.Tag T) :
    (s.erase t).unknown = s.unknown := by
  apply congrArg ofBits
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [erase, toBits, ofBits, bits_word, BitVec.getElem_and, BitVec.getElem_not]
  cases h : (mask t)[i] with
  | false => simp
  | true => simp [mask_known t h]

end Silmaril.Proofs.CEnum
