module

public import Silmaril.Prelude.RustLayout.Defs
import all Init.Data.Nat.Power2.Basic
import Silmaril.Prelude.OffsetSet.Placement.Thms

public section
namespace Silmaril.Proofs.Prelude.RustLayout

open Silmaril.RustLayout OffsetSet.Placement
variable {t : ScalarABI.Target}

theorem fromSizeAlign?_eq_some (s a : Nat) (l : RustLayout t) :
    fromSizeAlign? t s a = some l ↔ l.size = s ∧ l.align = a := by
  constructor
  · unfold fromSizeAlign?
    split <;> simp_all
    intro h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rw [fromSizeAlign?, dite_eq_left l.valid]

theorem natural_alignment (ls : List (RustLayout t)) :
    (ABI.natural t ls).alignment = (ls.map RustLayout.align).foldr max 1 := by
  have fields : (ABI.natural t ls).fields = ls.map toField := by
    simp [ABI.natural, ABI.Plan.fields, ABI.Plan.ofFn, toField, Function.comp_def]
  have powers : ∀ f ∈ ls.map toField, ∃ k : Nat, f.align = 2 ^ k := by
    intro f hf
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hf
    exact l.powerOfTwo
  rw [ABI.Plan.alignment, fields, alignment_pow2 _ powers, List.map_map]
  rfl

theorem extend?_plan (l r : RustLayout t) :
    l.extend? r = (ofPlan? t (ABI.natural t [l, r]) false).map
      (·, (r.toField.at 1 l.size).span.start) := by
  have hz : alignUp 0 l.align = 0 := Nat.eq_zero_of_le_zero
    (alignUp_le l.positive (Nat.le_refl 0) (Nat.dvd_zero _))
  unfold ofPlan?
  rw [natural_alignment]
  change _ = (fromSizeAlign? t (alignUp (alignUp 0 l.align + l.size) r.align + r.size)
    (max l.align (max r.align 1))).map _
  rw [hz, Nat.zero_add, Nat.max_eq_left r.positive]
  rfl

theorem stride_eq_size (l : RustLayout t) (h : l.align ∣ l.size) : l.stride = l.size :=
  Nat.le_antisymm (alignUp_le l.positive (Nat.le_refl _) h) (le_alignUp _ l.positive)

theorem repeat?_array? (l : RustLayout t) (n : Nat) (h : l.align ∣ l.size) :
    l.repeat? n = (l.array? n).map (·, l.size) := by
  rw [array?, ite_eq_left h, repeat?, repeatPacked?, stride_eq_size l h]
  by_cases hn : n ≤ usizeMax t
  · simp only [ite_eq_left hn]
    cases n <;> simp [Nat.succ_mul]
  · simp [hn]

end Silmaril.Proofs.Prelude.RustLayout
