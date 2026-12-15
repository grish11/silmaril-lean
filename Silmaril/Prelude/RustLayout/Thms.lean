module

public import Silmaril.Prelude.RustLayout.Defs
import Silmaril.Prelude.OffsetSet.Placement.Thms
import Silmaril.Proofs.Prelude.RustLayout.Geometry

/-! # Allocation bounds, ABI round trips and agreement with ordered placement -/

public section
namespace Silmaril.RustLayout

open OffsetSet.Placement
variable {t : ScalarABI.Target}

@[simp] theorem abi_size (l : RustLayout t) : ABI.size t l = l.size := rfl
@[simp] theorem abi_alignment (l : RustLayout t) : ABI.alignment t l = l.align := rfl

theorem size_le (l : RustLayout t) : l.size ≤ isizeMax t :=
  (le_alignUp _ l.positive).trans l.valid.2

@[simp] theorem fromSizeAlign?_isSome (s a : Nat) :
    (fromSizeAlign? t s a).isSome ↔ Valid t s a := by
  unfold fromSizeAlign?
  split <;> simp [*]
  assumption

@[simp] theorem fromSizeAlign?_eq_some (s a : Nat) (l : RustLayout t) :
    fromSizeAlign? t s a = some l ↔ l.size = s ∧ l.align = a :=
  Proofs.Prelude.RustLayout.fromSizeAlign?_eq_some s a l

@[simp] theorem ofField?_toField (l : RustLayout t) : ofField? t l.toField = some l :=
  (fromSizeAlign?_eq_some _ _ _).mpr ⟨rfl, rfl⟩

theorem ofField?_eq_some (f : Field) (l : RustLayout t) :
    ofField? t f = some l ↔ l.toField = f := by
  cases f
  simp [ofField?, toField, ABI.field]

@[simp] theorem layout_eq_toField (l : RustLayout t) : LayoutLike.layout l = l.toField := rfl

theorem sequence?_isSome (ls : List Layout) (pad : Bool) :
    (sequence? t ls pad).isSome ↔ (∀ l ∈ ls, Valid t l.size l.align) ∧
      Valid t (endOffset ls pad) (alignment ls) := by
  by_cases h : ∀ l ∈ ls, Valid t l.size l.align
  · rw [sequence?, ite_eq_left h, and_iff_right h]; simp
  · rw [sequence?, ite_eq_right h]; simp [h]

/-- On success, the layout and every row agree exactly with ordered placement. -/
theorem sequence?_eq_some (ls : List Layout) (pad : Bool) (layout : RustLayout t) (rs : List Row) :
    sequence? t ls pad = some (layout, rs) ↔ (∀ l ∈ ls, Valid t l.size l.align) ∧
      layout.size = endOffset ls pad ∧ layout.align = alignment ls ∧ place ls = rs := by
  unfold sequence?; split <;> simp_all [and_assoc]

theorem stride_eq_size (l : RustLayout t) (h : l.align ∣ l.size) : l.stride = l.size :=
  Proofs.Prelude.RustLayout.stride_eq_size l h

theorem padToAlign_aligned (l : RustLayout t) : l.align ∣ l.padToAlign.size :=
  dvd_alignUp _ _

@[simp] theorem padToAlign_idem (l : RustLayout t) : l.padToAlign.padToAlign = l.padToAlign := by
  have h := stride_eq_size l.padToAlign (padToAlign_aligned l)
  simpa [padToAlign] using h

theorem alignTo?_eq_some (l k : RustLayout t) (a : Nat) :
    l.alignTo? a = some k ↔ Alignment t a ∧ k.size = l.size ∧ k.align = max l.align a := by
  unfold alignTo?
  split <;> simp [*]
  exact fun _ _ => ‹Alignment t a›

/-- LCM placement reduces to Rust's maximum on any list of allocation layouts. -/
theorem natural_alignment (ls : List (RustLayout t)) :
    (ABI.natural t ls).alignment = (ls.map RustLayout.align).foldr max 1 :=
  Proofs.Prelude.RustLayout.natural_alignment ls

/-- The checked two-field plan gives exactly the extended layout, including failure. -/
theorem extend?_plan (l r : RustLayout t) :
    l.extend? r = (ofPlan? t (ABI.natural t [l, r]) false).map
      (·, (r.toField.at 1 l.size).span.start) :=
  Proofs.Prelude.RustLayout.extend?_plan l r

theorem extend?_eq_some (l r k : RustLayout t) (offset : Nat) :
    l.extend? r = some (k, offset) ↔
      offset = alignUp l.size r.align ∧ k.size = offset + r.size ∧ k.align = max l.align r.align := by
  simp [extend?, Option.map_eq_some_iff, Field.at, toField, ABI.field, Span.stop]
  grind

theorem extendPacked?_eq_some (l r k : RustLayout t) :
    l.extendPacked? r = some k ↔ k.size = l.size + r.size ∧ k.align = l.align :=
  fromSizeAlign?_eq_some _ _ _

theorem repeat?_eq_some (l k : RustLayout t) (n step : Nat) :
    l.repeat? n = some (k, step) ↔ n ≤ usizeMax t ∧ step = l.stride ∧
      k.size = (if n = 0 then 0 else (n - 1) * step + l.size) ∧ k.align = l.align := by
  unfold repeat?
  split <;> simp [*, Option.map_eq_some_iff]
  grind

theorem repeatPacked?_eq_some (l k : RustLayout t) (n : Nat) :
    l.repeatPacked? n = some k ↔ n ≤ usizeMax t ∧ k.size = n * l.size ∧ k.align = l.align := by
  unfold repeatPacked?
  split <;> simp_all

/-- For sized type layouts ordinary repetition and array agree, including at length zero. -/
theorem repeat?_array? (l : RustLayout t) (n : Nat) (h : l.align ∣ l.size) :
    l.repeat? n = (l.array? n).map (·, l.size) :=
  Proofs.Prelude.RustLayout.repeat?_array? l n h

end Silmaril.RustLayout

namespace Silmaril.RustLayout.BoundedLike

variable {τ : Type _} (t : ScalarABI.Target) [ABI.Aligned t τ] [BoundedLike t τ]

@[simp] theorem toField_toLayout (x : τ) : (toLayout t x).toField = ABI.field t x := rfl

@[simp] theorem ofABI?_eq_some (x : τ) : RustLayout.ofABI? t t x = some (toLayout t x) :=
  RustLayout.ofField?_toField (toLayout t x)

instance : ABI.PreservesLayout t t (toLayout t : τ → RustLayout t) :=
  ABI.PreservesLayout.of_sameLayout fun _ => rfl

end Silmaril.RustLayout.BoundedLike
