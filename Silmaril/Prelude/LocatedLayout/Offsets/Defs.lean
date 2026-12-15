module

public import Silmaril.Prelude.Layout.Defs
public import Silmaril.Prelude.OffsetSet.Thms

/-! # Finite relative spans in an object -/

@[expose] public section
namespace Silmaril.LocatedLayout

open OffsetSet
variable {T : Type*}

/-- Include the position of zero-width markers. The empty collection needs no storage. -/
def minimal [HasFiniteOffsets T] (x : T) : Layout :=
  .packed (((toSorted x).spans.map Span.stop).foldr max 0)

instance (priority := low) minimalLayout [HasFiniteOffsets T] : LayoutLike T := ⟨minimal⟩

/-- The original provider and its geometry remain available to callers. -/
class BoundedOffsets (T : Type*) [HasFiniteOffsets T] [LayoutLike T] : Prop where
  fits : ∀ x : T, FitsUpTo x (LayoutLike.layout x).size

/-- An explicit object width may include gaps, tail padding, or no selected spans at all. -/
structure Offsets (l : Layout) where
  spans : Sorted
  fits : FitsUpTo spans l.size

instance {l : Layout} : LayoutLike (Offsets l) := ⟨fun _ => l⟩
instance {l : Layout} : HasFiniteOffsets (Offsets l) := .ofFn Offsets.spans
instance {l : Layout} : BoundedOffsets (Offsets l) :=
  ⟨fun x => x.fits.congr rfl⟩

end Silmaril.LocatedLayout
