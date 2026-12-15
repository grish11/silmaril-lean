module

public import Silmaril.Prelude.LocatedLayout.Defs
public import Silmaril.Prelude.LocatedLayout.Iso.Thms
public import Silmaril.Prelude.OffsetSet.Operations.Shift.Thms

/-! # Bounds and translation of located objects -/

@[expose] public section
namespace Silmaril.LocatedLayout

open OffsetSet OffsetSet.Operations
variable {T : Type*} {l : Layout}

theorem stride_spec (l : Layout) : l.size ≤ stride l ∧ l.align ∣ stride l :=
  ⟨l.alignment.le_alignUp _, l.alignment.aligned_alignUp _⟩

theorem stride_le {n : Nat} (h : l.size ≤ n) (a : l.align ∣ n) : stride l ≤ n :=
  l.alignment.alignUp_le h a

@[simp] theorem at?_isSome (l : Layout) (n : Nat) : (at? l n).isSome ↔ l.align ∣ n := by
  unfold at? AlignedNat.ofNat?
  split <;> simp_all [Option.map, Layout.alignment, Alignment.Aligned]; assumption

theorem Location.bounds (x : Location l) :
    x.base.val ≤ x.address ∧ x.address < x.base.val + l.size :=
  ⟨Nat.le_add_right _ _, Nat.add_lt_add_left x.offset.isLt _⟩

@[simp] theorem Location.weaken_address {k : Layout} (x : Location l) (h : Stronger l k) :
    (x.weaken h).address = x.address := rfl

/-- The relative byte can be recovered uniquely in the half-open object span. -/
theorem byte_address_iff (x : LocatedLayout) (n : Nat) :
    (∃ i, (x.byte i).address = n) ↔ x.span.start ≤ n ∧ n < x.span.stop := by
  simp only [byte, Location.address, span, Span.stop]
  exact ⟨fun ⟨i, h⟩ => by omega, fun h => ⟨⟨n - x.base.val, by omega⟩, by simp; omega⟩⟩

theorem byte_injective (x : LocatedLayout) : Function.Injective (fun i => (x.byte i).address) :=
  fun _ _ h => Fin.ext (Nat.add_left_cancel h)

variable [HasFiniteOffsets T] [LayoutLike T]

section
variable [BoundedOffsets T]

@[simp] theorem Based.at?_isSome (x : T) (n : Nat) :
    (Based.at? x n).isSome ↔ (LayoutLike.layout x).align ∣ n := by
  unfold Based.at? AlignedNat.ofNat?
  split <;> simp_all [Option.map, Layout.alignment, Alignment.Aligned]; assumption

theorem Based.move_absolute (x : Based T) (d : AlignedNat (LayoutLike.layout x.relative).alignment) :
    absolute (x.move d) = shiftFinite d.val (absolute x) :=
  (shiftFinite_add d.val x.base.val x.relative).symm

end

variable [LocatedLike T] (x : T)

theorem absolute_offsets : offsets (absolute x) = shift (origin x).base.val x :=
  offsets_shiftFinite _ _

theorem absolute_covered : covered (absolute x) = ((origin x).base.val + ·) '' covered x :=
  covered_shift (absolute_offsets x)

theorem absolute_fits [BoundedOffsets T] : Fits (absolute x) (origin x).span.start (origin x).span.stop :=
  (fits_shift_iff (lo := 0) (absolute_offsets x)).mpr (BoundedOffsets.fits x)

theorem absolute_disjoint_iff : PairwiseDisjoint (absolute x) ↔ PairwiseDisjoint x :=
  disjoint_shift_iff (absolute_offsets x)

end Silmaril.LocatedLayout
