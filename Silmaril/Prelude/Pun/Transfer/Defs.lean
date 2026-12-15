module

public import Silmaril.Prelude.Pun.Defs

/-! # Numeric alignment conditions for typed accesses

Addresses are absolute natural byte coordinates. These predicates imply
nothing about allocations, lifetime, pointer provenance or legal aliasing.
-/

@[expose] public section
namespace Silmaril.Pun

abbrev AlignedAt (l : Layout) (addr : Nat) : Prop := l.alignment.Aligned addr

variable {S T : Type _} {gs : S → Layout} {gt : T → Layout}
variable (s : LayoutRep.Model S gs) (t : LayoutRep.Model T gt)

/-- A common image and alignment for typed accesses at two specified addresses. -/
def Across (x : S) (y : T) (src dst : Nat) : Prop :=
  Pun s t x y ∧ AlignedAt (gs x) src ∧ AlignedAt (gt y) dst

/-- A single address must satisfy both alignments. -/
abbrev At (x : S) (y : T) (addr : Nat) : Prop := Across s t x y addr addr

end Silmaril.Pun
