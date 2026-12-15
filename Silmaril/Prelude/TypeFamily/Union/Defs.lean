module

public import Silmaril.Prelude.TypeFamily.Thms
public import Silmaril.Prelude.CLayout.Thms
public import Silmaril.Prelude.Layout.Refinement.Defs
public import Silmaril.Prelude.LocatedLayout.Offsets.Thms

/-! # Families sharing a declared storage bound -/

@[expose] public section
namespace Silmaril

universe u v i
variable {F : Type u} {T : Type v} {I : Type i}

/-- Relative finite spans whose endpoints fit the selected geometry. -/
abbrev StructLike := LocatedLayout.BoundedOffsets

/-- Arms start at zero. The bound concerns effective member geometry. -/
class UnionLike (F : Type u) (T : outParam (Type v)) [LayoutLike F] [LayoutLike T] where
  Index : F → Type i
  packed : F → Bool
  arm : (x : F) → Index x → T
  bound : ∀ x k, Layout.Refines (LayoutLike.layout x)
    (CLayout.effective (packed x) (LayoutLike.layout (arm x k)))

/-- The caller supplies a common bound for an unrestricted index type. -/
structure LayoutFamily (I : Type i) (T : Type v) [LayoutLike T] where
  layout : Layout
  packed : Bool
  arm : I → T
  bound : ∀ k, Layout.Refines layout (CLayout.effective packed (LayoutLike.layout (arm k)))

namespace LayoutFamily
variable [LayoutLike T]

instance : LayoutLike (LayoutFamily I T) := ⟨layout⟩
instance : UnionLike (LayoutFamily I T) T := ⟨fun _ => I, packed, arm, bound⟩

/-- Preserve the original carrier, width and alignment, even for unpadded objects. -/
def singleton (x : T) : LayoutFamily Unit T :=
  ⟨LayoutLike.layout x, false, fun _ => x, fun _ => ⟨le_rfl, Nat.dvd_refl _⟩⟩

/-- Use C union placement, which can include tail padding. -/
def ofFin {n : Nat} (arms : Fin n → T) (packed := false) : LayoutFamily (Fin n) T :=
  let fields := LayoutLike.layout ∘ arms
  let l := TypeFamily.union fields packed
  ⟨l.field, packed, arms, fun k => by
    change Layout.Refines l.field (CLayout.effective packed (fields k))
    rw [← TypeFamily.union_member]
    exact ⟨(Nat.le_add_left _ _).trans (l.bound k), l.member_dvd k⟩⟩

def ofList (arms : List T) (packed := false) : LayoutFamily (Fin arms.length) T :=
  ofFin arms.get packed

end LayoutFamily

namespace UnionLike.Singleton

/-- Opt in to viewing a bounded span provider as its own single arm. -/
scoped instance (priority := low - 1) [LayoutLike T] [OffsetSet.HasFiniteOffsets T]
    [StructLike T] : UnionLike T T where
  Index _ := Unit
  packed _ := false
  arm x _ := x
  bound x := (LayoutFamily.singleton x).bound

end UnionLike.Singleton

namespace UnionLike
variable [LayoutLike F] [LayoutLike T] [UnionLike F T] (x : F) (k : Index x)

theorem size_le : (LayoutLike.layout (arm x k)).size ≤ (LayoutLike.layout x).size := by
  have h := (bound x k).1
  cases p : packed x <;> simpa [CLayout.effective, p, OffsetSet.Placement.Field.packed] using h

theorem align_dvd (natural : packed x = false) :
    (LayoutLike.layout (arm x k)).align ∣ (LayoutLike.layout x).align := by
  simpa [CLayout.effective, natural] using (bound x k).2

theorem spans_fit [OffsetSet.HasFiniteOffsets T] [StructLike T] :
    OffsetSet.FitsUpTo (arm x k) (LayoutLike.layout x).size :=
  (LocatedLayout.minimal_le_iff _ _).mp
    (((LocatedLayout.minimal_le_iff _ _).mpr (LocatedLayout.BoundedOffsets.fits _)).trans (size_le x k))

end UnionLike
end Silmaril
