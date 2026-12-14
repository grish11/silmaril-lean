module

public import Silmaril.Prelude.OffsetSet.Named.Thms
public import Silmaril.Prelude.OffsetSet.Category.Thms

/-! # Categories of complete labelled layouts

Functions preserve the labelled projection, including tags and zero-width rows.
The normal forms are terminal. In the opposite categories the same
conversions, read as opposite arrows, exhibit initiality.
-/

@[expose] public section

namespace Silmaril.OffsetSet.Named

open CategoryTheory CategoryTheory.Limits Opposite
open Image (SpecificObj)

abbrev SetObj (L : Type) := SpecificObj (Set (Row L))
abbrev FiniteObj (L : Type) := SpecificObj (Finite L)
abbrev DisjointObj (L : Type) := SpecificObj (Disjoint L)

variable {L M : Type}

namespace SetObj

abbrev of (H : Type) [HasRows L H] : SetObj L :=
  ⟨@Image.SpecificBundle.mk _ H (Image.ofFn rows) (Canon.ofFn rows), fun _ => trivial⟩

abbrev normal (L : Type) : SetObj L := SpecificObj.raw (Set (Row L))
abbrev normalize (X : SetObj L) : X ⟶ normal L := SpecificObj.toRaw _ X
abbrev terminal (L : Type) : IsTerminal (normal L) := SpecificObj.rawTerminal _
abbrev opNormalize (X : SetObj L) : op (normal L) ⟶ op X := (normalize X).op
abbrev opInitial (L : Type) : IsInitial (op (normal L)) := (terminal L).op

abbrev forgetLabels : SetObj L ⥤ OffsetSet.SetObj := SpecificObj.mapValue erase
abbrev relabel (f : L → M) : SetObj L ⥤ SetObj M := SpecificObj.mapValue (Named.relabel f)

end SetObj

namespace FiniteObj

abbrev of (H : Type) [HasFiniteRows L H] : FiniteObj L :=
  ⟨@Image.SpecificBundle.mk _ H (Image.ofFn toFinite) (Canon.ofFn toFinite), fun _ => trivial⟩

abbrev normal (L : Type) : FiniteObj L := SpecificObj.raw (Finite L)
abbrev normalize (X : FiniteObj L) : X ⟶ normal L := SpecificObj.toRaw _ X
abbrev terminal (L : Type) : IsTerminal (normal L) := SpecificObj.rawTerminal _
abbrev opNormalize (X : FiniteObj L) : op (normal L) ⟶ op X := (normalize X).op
abbrev opInitial (L : Type) : IsInitial (op (normal L)) := (terminal L).op

abbrev toSet : FiniteObj L ⥤ SetObj L := SpecificObj.mapValue Finite.members

abbrev forgetLabels : FiniteObj L ⥤ OffsetSet.FiniteObj := SpecificObj.mapValue Finite.sorted
abbrev relabel (f : L → M) : FiniteObj L ⥤ FiniteObj M := SpecificObj.mapValue (Finite.relabel f)

end FiniteObj

namespace DisjointObj

abbrev of (H : Type) [HasDisjointRows L H] : DisjointObj L :=
  ⟨@Image.SpecificBundle.mk _ H (Image.ofFn toNamedDisjoint) (Canon.ofFn toNamedDisjoint), fun _ => trivial⟩

abbrev normal (L : Type) : DisjointObj L := SpecificObj.raw (Disjoint L)
abbrev normalize (X : DisjointObj L) : X ⟶ normal L := SpecificObj.toRaw _ X
abbrev terminal (L : Type) : IsTerminal (normal L) := SpecificObj.rawTerminal _
abbrev opNormalize (X : DisjointObj L) : op (normal L) ⟶ op X := (normalize X).op
abbrev opInitial (L : Type) : IsInitial (op (normal L)) := (terminal L).op

abbrev toFinite : DisjointObj L ⥤ FiniteObj L := SpecificObj.mapValue Disjoint.val
abbrev toSet : DisjointObj L ⥤ SetObj L := SpecificObj.mapValue (Finite.members ∘ Disjoint.val)

abbrev forgetLabels : DisjointObj L ⥤ OffsetSet.DisjointObj := SpecificObj.mapValue toDisjoint
abbrev relabel (f : L → M) : DisjointObj L ⥤ DisjointObj M := SpecificObj.mapValue (Disjoint.relabel f)

end DisjointObj
end Silmaril.OffsetSet.Named
