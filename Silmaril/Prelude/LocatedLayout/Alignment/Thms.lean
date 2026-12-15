module

public import Silmaril.Prelude.LocatedLayout.Alignment.Defs
public import Silmaril.Prelude.Layout.Alignment.Thms
import Silmaril.Proofs.Prelude.LocatedLayout.Alignment

/-! # Alignment as an order on admissible bases -/

@[expose] public section
namespace Silmaril.LocatedLayout

variable (l k : Layout) (a b : Alignment)

theorem above_iff : Above l a ↔ ∀ base : Nat, l.align ∣ base → a.val ∣ base :=
  ⟨fun h => (Alignment.le_iff_aligned a l.alignment).mp h.dvd,
   fun h => ⟨(Alignment.le_iff_aligned a l.alignment).mpr h⟩⟩

theorem below_iff : Below l a ↔ ∀ base : Nat, a.val ∣ base → l.align ∣ base :=
  ⟨fun h => (Alignment.le_iff_aligned l.alignment a).mp h.dvd,
   fun h => ⟨(Alignment.le_iff_aligned l.alignment a).mpr h⟩⟩

theorem unaligned_iff : IsUnaligned l ↔ l.align = 1 :=
  ⟨fun h => Nat.dvd_antisymm h.dvd (Nat.one_dvd _), fun h => ⟨by rw [h]; exact Nat.one_dvd _⟩⟩

theorem stronger_iff (h : l.size = k.size) :
    Stronger l k ↔ ∀ base : Nat, l.align ∣ base → k.align ∣ base :=
  (and_iff_right h).trans (Alignment.le_iff_aligned k.alignment l.alignment)

theorem weaker_iff (h : l.size = k.size) :
    Weaker l k ↔ ∀ base : Nat, k.align ∣ base → l.align ∣ base :=
  stronger_iff k l h.symm

theorem stronger_and_weaker_iff : Stronger l k ∧ Weaker l k ↔ l = k := by
  constructor
  · rintro ⟨⟨s, h⟩, _, g⟩; cases l; cases k; cases s; cases Nat.dvd_antisymm h g; rfl
  · rintro rfl; exact ⟨⟨rfl, Nat.dvd_refl _⟩, ⟨rfl, Nat.dvd_refl _⟩⟩

@[simp] theorem apply_size (m : Mode) : (m.apply a l).size = l.size := rfl

instance : Above (Mode.fixed.apply a l) a := ⟨Nat.dvd_refl _⟩
instance : Below (Mode.fixed.apply a l) a := ⟨Nat.dvd_refl _⟩
instance : Above (Mode.minimum.apply a l) a := ⟨Nat.dvd_lcm_right _ _⟩
instance : Below (Mode.maximum.apply a l) a := ⟨Nat.gcd_dvd_right _ _⟩

theorem minimum_stronger : Stronger (Mode.minimum.apply a l) l :=
  ⟨rfl, Nat.dvd_lcm_left _ _⟩

theorem maximum_weaker : Weaker (Mode.maximum.apply a l) l :=
  ⟨rfl, Nat.gcd_dvd_left _ _⟩

theorem minimum_le_iff (c : Alignment) : Mode.minimum.combine a b ≤ c ↔ b ≤ c ∧ a ≤ c :=
  Nat.lcm_dvd_iff

theorem le_maximum_iff (c : Alignment) : c ≤ Mode.maximum.combine a b ↔ c ≤ b ∧ c ≤ a :=
  Nat.dvd_gcd_iff

theorem powers_of_two {i j : Nat} (h : l.align = 2^i) (g : a.val = 2^j) :
    (Mode.minimum.apply a l).align = max l.align a.val ∧
    (Mode.maximum.apply a l).align = min l.align a.val := by
  simpa only [Mode.apply, Mode.combine, Alignment.join, Layout.ofSizeAlign, Layout.alignment, h, g] using
    Proofs.Prelude.LocatedLayout.pow2 i j

universe u v

variable {T : Type u} {A : Type v} {m : Mode} {r : Request}

instance [HasLayout T] [p : Resolve ScalarABI.Target.x86_64SysV r]
    [h : Above (m.apply p.multiple (layoutOf T)) a] :
    Above (layoutOf (Realigned m r T)) a := h

instance (abi : A) [HasLayoutIn abi T] [p : Resolve abi r]
    [h : Above (m.apply p.multiple (layoutIn abi T)) a] :
    Above (layoutIn abi (Realigned m r T)) a := h

instance [HasLayout T] [p : Resolve ScalarABI.Target.x86_64SysV r]
    [h : Below (m.apply p.multiple (layoutOf T)) a] :
    Below (layoutOf (Realigned m r T)) a := h

instance (abi : A) [HasLayoutIn abi T] [p : Resolve abi r]
    [h : Below (m.apply p.multiple (layoutIn abi T)) a] :
    Below (layoutIn abi (Realigned m r T)) a := h

end Silmaril.LocatedLayout
