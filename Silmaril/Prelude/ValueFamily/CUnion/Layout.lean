module

public import Silmaril.Prelude.ValueFamily.CUnion.Defs
public import Silmaril.Prelude.ValueFamily.CStruct.Layout
public import Silmaril.Prelude.CUnion.Defs

/-! # Overlapping payloads and separately stored codes -/

@[expose] public section
namespace Silmaril.ValueFamily

variable {A : Type} (abi : A) (F : Type) [Family.{0,0,0} F] [Ordered F]

/-- Geometry of the declared alternatives, in declaration order. A grouped arm
can have geometry without its Lean tuple type having a standalone layout. -/
class ArmLayouts (abi : A) (F : Type) [Family.{0,0,0} F] [Ordered F] where
  member : Fin (Ordered.count F) → Layout

instance (priority := low) [l : FieldLayouts abi F] : ArmLayouts abi F :=
  ⟨fun j => (l.atTag (fromFin F j)).layout⟩

/-- An injective code table indexed by declaration order, independent of ABI. -/
class StoredTags (Code : Type) where
  tags : Silmaril.CUnion.Tags Code (Ordered.count F)

variable (Code : Type)

def StoredTags.encode [s : StoredTags F Code] (t : Tag F) : Code :=
  s.tags.value (toFin F t)

def StoredTags.decode? [s : StoredTags F Code] [DecidableEq Code] (c : Code) : Option (Tag F) :=
  (s.tags.index? c).map (fromFin F)

variable {packed payloadPacked : Bool}

def TaggedUnion.code [StoredTags F Code] (x : TaggedUnion abi F Code packed payloadPacked) : Code :=
  StoredTags.encode F Code x.payload.tag

variable [l : ArmLayouts abi F]

namespace CUnion

def placement (packed := false) : CLayout.Layout (Ordered.count F) :=
  CLayout.aggregate .union packed l.member

def offset (t : Tag F) (packed := false) : Nat :=
  (placement abi F packed).offset (toFin F t)

instance : HasLayoutIn abi (CUnion abi F packed) := ⟨(placement abi F packed).field⟩
instance : HasLayout (CUnion abi F packed) := ⟨(placement abi F packed).field⟩

end CUnion

namespace TaggedUnion

variable [HasLayoutIn abi Code]

/-- The outer record contains a leading code and one complete union payload.
Outer packing leaves any internal padding of the payload intact. -/
def placement [StoredTags F Code] (packed := false) (payloadPacked := false) : CLayout.Layout 2 :=
  CLayout.aggregate .struct packed [layoutIn abi Code, (CUnion.placement abi F payloadPacked).field].get

variable [StoredTags F Code]

def tagOffset (packed := false) (payloadPacked := false) : Nat :=
  (placement abi F Code packed payloadPacked).offset 0

def payloadOffset (packed := false) (payloadPacked := false) : Nat :=
  (placement abi F Code packed payloadPacked).offset 1

instance : HasLayoutIn abi (TaggedUnion abi F Code packed payloadPacked) :=
  ⟨(placement abi F Code packed payloadPacked).field⟩
instance : HasLayout (TaggedUnion abi F Code packed payloadPacked) :=
  ⟨(placement abi F Code packed payloadPacked).field⟩

end TaggedUnion
end Silmaril.ValueFamily
