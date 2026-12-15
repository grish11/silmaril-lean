module

public import Silmaril.Prelude.CLayout.Defs
public import Silmaril.Prelude.Layout.Alignment.Defs

/-! # Object geometry independent of any byte representation -/

@[expose] public section
namespace Silmaril

universe u v
variable {A : Type v} {α : Type u}

/-- Byte count without a declared alignment. -/
structure Size where
  size : Nat
  deriving DecidableEq, Repr

class SizeLike (α : Type u) where
  size : α → Nat

instance : SizeLike Size := ⟨Size.size⟩

class HasSize (α : Type u) where
  size : Nat

class HasSizeIn (abi : A) (α : Type u) where
  size : Nat

abbrev byteSizeOf (α : Type u) [HasSize α] : Nat := HasSize.size α
abbrev byteSizeIn (abi : A) (α : Type u) [HasSizeIn abi α] : Nat := HasSizeIn.size abi α

/-- Size in bytes and a positive byte alignment. Size may be zero. -/
abbrev Layout := OffsetSet.Placement.Field

def Layout.ofSizeAlign (size : Nat) (alignment : Alignment) : Layout :=
  ⟨size, alignment.val, alignment.positive⟩

def Layout.alignment (l : Layout) : Alignment := ⟨l.align, l.positive⟩

/-- A value describes a layout. Different values may describe different layouts. -/
class LayoutLike (α : Type u) where
  layout : α → Layout

instance : LayoutLike Layout := ⟨id⟩
instance : LayoutLike ScalarABI.Storage := ⟨fun s => ⟨s.size, s.align, s.positive⟩⟩
instance : LayoutLike OffsetSet.Placement.Row := ⟨OffsetSet.Placement.Row.field⟩
instance {n : Nat} : LayoutLike (CLayout.Layout n) := ⟨CLayout.Layout.field⟩

instance [LayoutLike α] (x : α) : CoeDep α x Layout := ⟨LayoutLike.layout x⟩

def LayoutLike.size [LayoutLike α] (x : α) : Nat := (layout x).size
def LayoutLike.align [LayoutLike α] (x : α) : Nat := (layout x).align

def LayoutLike.alignment [LayoutLike α] (x : α) : Alignment := (layout x).alignment

instance (priority := low) [LayoutLike α] : SizeLike α := ⟨LayoutLike.size⟩

/-- Fixed geometry of a type in the default interpretation. -/
class HasLayout (α : Type u) where
  layout : Layout

/-- Fixed geometry of a type in an explicitly selected profile. -/
class HasLayoutIn (abi : A) (α : Type u) where
  layout : Layout

abbrev layoutOf (α : Type u) [HasLayout α] : Layout := HasLayout.layout α
abbrev layoutIn (abi : A) (α : Type u) [HasLayoutIn abi α] : Layout := HasLayoutIn.layout abi α

/-- Any profile for C scalar leaves can interpret a finite C type tree. -/
instance (priority := low) {P : Type} (abi : P) (T : Type) [CLayout.HasType T]
    [ABI.Aligned abi ScalarABI.CScalar] : HasLayoutIn abi T :=
  ⟨(CLayout.HasType.ty T).field abi⟩

/-- A type can override this fallback without changing explicit profile queries. -/
instance (priority := low) [HasLayoutIn ScalarABI.Target.x86_64SysV α] : HasLayout α :=
  ⟨layoutIn ScalarABI.Target.x86_64SysV α⟩

instance (priority := low) [HasLayout α] : HasSize α := ⟨(layoutOf α).size⟩

instance (priority := low) (abi : A) [HasLayoutIn abi α] : HasSizeIn abi α :=
  ⟨(layoutIn abi α).size⟩

instance (priority := low - 1) [HasSizeIn ScalarABI.Target.x86_64SysV α] : HasSize α :=
  ⟨byteSizeIn ScalarABI.Target.x86_64SysV α⟩

namespace Layout

inductive Error where
  | opaque
  | unknown
  | invalidAlignment
  deriving DecidableEq, Repr

abbrev Result := Except Error Layout

/-- Validate untrusted geometry at the boundary. -/
def ofPair (p : Nat × Nat) : Result :=
  match OffsetSet.Placement.Field.ofPair? p with
  | some l => .ok l
  | none => .error .invalidAlignment

end Layout

namespace ABI

/-- A map into validated layouts is itself a total ABI profile. -/
instance (f : α → Layout) : Aligned f α where
  size x := (f x).size
  alignment x := (f x).align
  positive x := (f x).positive

/-- Ordered geometry for a sequence of type codes. -/
def layouts (abi : A) [Aligned abi α] (ids : List α) : List Layout :=
  ids.map (field abi)

class PartialLayout (abi : A) (ι : Type u) where
  lookup : ι → Layout.Result

abbrev lookupLayout (abi : A) [PartialLayout abi α] (id : α) : Layout.Result :=
  PartialLayout.lookup (abi := abi) id

/-- Stop at the first error, without returning a truncated layout. -/
def lookupLayouts (abi : A) [PartialLayout abi α] (ids : List α) : Except Layout.Error (List Layout) :=
  ids.mapM (lookupLayout abi)

instance (f : α → Layout.Result) : PartialLayout f α := ⟨f⟩

instance (priority := low) (abi : A) [Aligned abi α] : PartialLayout abi α :=
  ⟨fun id => .ok (field abi id)⟩

end ABI

class HasPartialLayout (α : Type u) where
  layout : Layout.Result

class HasPartialLayoutIn (abi : A) (α : Type u) where
  layout : Layout.Result

abbrev partialLayoutOf (α : Type u) [HasPartialLayout α] : Layout.Result :=
  HasPartialLayout.layout α

abbrev partialLayoutIn (abi : A) (α : Type u) [HasPartialLayoutIn abi α] : Layout.Result :=
  HasPartialLayoutIn.layout abi α

instance (priority := low) (abi : A) [HasLayoutIn abi α] : HasPartialLayoutIn abi α :=
  ⟨.ok (layoutIn abi α)⟩

instance (priority := low) [HasLayout α] : HasPartialLayout α := ⟨.ok (layoutOf α)⟩

instance (priority := low - 1) [HasPartialLayoutIn ScalarABI.Target.x86_64SysV α] :
    HasPartialLayout α := ⟨partialLayoutIn ScalarABI.Target.x86_64SysV α⟩

end Silmaril

namespace Silmaril.CLayout

variable {ι A : Type} {n : Nat}

/-- Size and effective alignment of descendants in declaration order.
An array needs one element description since every element uses the same stride. -/
def Ty.innerStorage (t : Ty ι) (abi : A) [ABI.Aligned abi ι] : List Silmaril.Layout :=
  match t with
  | .leaf _ => []
  | .array elem _ => elem.field abi :: elem.innerStorage abi
  | .record _ packed _ fs =>
    (List.ofFn fun i =>
      effective packed ((fs i).field abi) :: (fs i).innerStorage abi).flatten

/-- Compare on the same record across two ABIs before reusing its field encoders.
Direct fields may move. Their widths and all internal placements are observed.
This checks geometry only and assumes the codecs implement the starting geometry. -/
def Record.fieldStorage (r : Record ι n) (abi : A) [ABI.Aligned abi ι] :
    List (Nat × List Silmaril.Layout) :=
  List.ofFn fun i => (((r.members i).field abi).size, (r.members i).innerStorage abi)

end Silmaril.CLayout
