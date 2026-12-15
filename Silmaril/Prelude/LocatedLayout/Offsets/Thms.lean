module

public import Silmaril.Prelude.LocatedLayout.Offsets.Defs
import Silmaril.Proofs.Prelude.LocatedLayout.Offsets

/-! # Least width and checked construction of bounded offset sets -/

@[expose] public section
namespace Silmaril.LocatedLayout

open OffsetSet
variable {T : Type*} [HasFiniteOffsets T]

theorem minimal_le_iff (x : T) (n : Nat) : (minimal x).size ≤ n ↔ FitsUpTo x n :=
  Proofs.Prelude.LocatedLayout.minimal_le_iff x n

/-- This fallback certifies only the minimal geometry, never an overriding layout. -/
instance (priority := low) : @BoundedOffsets T _ minimalLayout :=
  ⟨fun x => (minimal_le_iff x _).mp le_rfl⟩

def Offsets.of (l : Layout) (x : T) (h : FitsUpTo x l.size) : Offsets l :=
  ⟨toSorted x, h.congr (offsets_toSorted x).symm⟩

def Offsets.of? (l : Layout) (x : T) : Option (Offsets l) :=
  if h : (minimal x).size ≤ l.size then some (.of l x ((minimal_le_iff x _).mp h))
  else none

@[simp] theorem Offsets.of?_isSome (l : Layout) (x : T) :
    (Offsets.of? l x).isSome ↔ FitsUpTo x l.size := by
  rw [← minimal_le_iff]; unfold Offsets.of?; split <;> simp_all

theorem Offsets.offsets_of (l : Layout) (x : T) (h : FitsUpTo x l.size) :
    offsets (Offsets.of l x h) = offsets x := offsets_toSorted x

end Silmaril.LocatedLayout
