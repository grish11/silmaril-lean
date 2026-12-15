module

public import Silmaril.Prelude.LocatedLayout.Alignment.Defs
public import Silmaril.Prelude.LocatedLayout.Offsets.Thms
public import Silmaril.Prelude.OffsetSet.Operations.Shift.Defs

/-! # Objects and relative offsets at aligned natural addresses -/

@[expose] public section
namespace Silmaril

/-- An object can have an origin even if it occupies zero bytes. -/
structure LocatedLayout where
  layout : Layout
  base : AlignedNat layout.alignment

namespace LocatedLayout

open OffsetSet
variable {T : Type*} {l : Layout}

/-- The least aligned spacing of nonoverlapping copies. It can exceed the byte width. -/
def stride (l : Layout) : Nat := l.alignment.alignUp l.size

def span (x : LocatedLayout) : Span := ⟨x.base.val, x.layout.size⟩

def at? (l : Layout) (n : Nat) : Option LocatedLayout :=
  (AlignedNat.ofNat? l.alignment n).map (mk l)

/-- An individual byte. Only the object base is required to be aligned. -/
structure Location (l : Layout) where
  base : AlignedNat l.alignment
  offset : Fin l.size

def Location.address (x : Location l) : Nat := x.base.val + x.offset.val

/-- Forget a stronger base constraint without moving the object or byte. -/
def Location.weaken {k : Layout} (x : Location l) (h : Stronger l k) : Location k :=
  ⟨AlignedNat.weaken x.base h.2, Fin.cast h.1 x.offset⟩

def byte (x : LocatedLayout) (i : Fin x.layout.size) : Location x.layout := ⟨x.base, i⟩

/-- Objects expose their base without requiring selected spans or byte images. -/
class LocatedLike (T : Type*) [LayoutLike T] where
  base : (x : T) → AlignedNat (LayoutLike.layout x).alignment

def origin [LayoutLike T] [LocatedLike T] (x : T) : LocatedLayout :=
  ⟨LayoutLike.layout x, LocatedLike.base x⟩

instance : LayoutLike LocatedLayout := ⟨layout⟩
instance : LocatedLike LocatedLayout := ⟨base⟩
instance : LayoutLike (Location l) := ⟨fun _ => l⟩
instance : LocatedLike (Location l) := ⟨Location.base⟩

/-- Retain the provider, including any member names and metadata. -/
structure Based (T : Type*) [HasFiniteOffsets T] [LayoutLike T] [BoundedOffsets T] where
  relative : T
  base : AlignedNat (LayoutLike.layout relative).alignment

abbrev Located (l : Layout) := Based (Offsets l)

variable [HasFiniteOffsets T] [LayoutLike T] [BoundedOffsets T]

def Based.at? (x : T) (n : Nat) : Option (Based T) :=
  (AlignedNat.ofNat? (LayoutLike.layout x).alignment n).map (Based.mk x)

def Based.move (x : Based T) (d : AlignedNat (LayoutLike.layout x.relative).alignment) : Based T :=
  ⟨x.relative, ⟨d.val + x.base.val, Nat.dvd_add d.property x.base.property⟩⟩

instance : LayoutLike (Based T) := ⟨fun x => LayoutLike.layout x.relative⟩
instance : LocatedLike (Based T) := ⟨Based.base⟩
instance : HasFiniteOffsets (Based T) where
  offsets x := offsets x.relative
  toSorted x := toSorted x.relative
  spec x := HasFiniteOffsets.spec x.relative
instance : BoundedOffsets (Based T) :=
  ⟨fun x => (BoundedOffsets.fits x.relative).congr rfl⟩

/-- Offset sets always use relative coordinates. Translate explicitly for absolute coordinates. -/
def absolute [LocatedLike T] (x : T) : Sorted :=
  Operations.shiftFinite (origin x).base.val x

variable {m : Mode} {r : Request}

instance : HasFiniteOffsets (Realigned m r T) where
  offsets x := offsets x.value
  toSorted x := toSorted x.value
  spec x := HasFiniteOffsets.spec x.value

instance [Resolve ScalarABI.Target.x86_64SysV r] : BoundedOffsets (Realigned m r T) :=
  ⟨fun x => (BoundedOffsets.fits x.value).congr rfl⟩

end LocatedLayout
end Silmaril
