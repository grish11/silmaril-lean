module

public import Silmaril.Prelude.CUnion.Derive
public import Silmaril.Prelude.CUnion.Thms
public import Silmaril.Prelude.ByteStruct.Derive

/-! Database cells with a sparse tag and a pointer whose pointee is immaterial. -/

@[expose] public section
namespace Silmaril.CUnion.Examples

open ScalarABI (Target)

@[c_union]
inductive Number where
  | integer (value : Int64)
  | real (value : Float)

abbrev Pointer := CLayout.Ranked .pointer UInt64

@[c_union tagged UInt16 (bytes = 7, numeric = 2)]
inductive Cell where
  | numeric (number : Number)
  | bytes (count : UInt32) (data : Pointer)

@[c_struct]
structure Row where
  flags : UInt8
  cell : Cell

@[c_union tagged Int8 [-128, 127] layout = Target.i386SysV]
inductive Event where
  | endOfStream
  | row (value : Row)

example : (layoutOf Cell).toPair = (24, 8) := by decide +kernel
example : (layoutIn Target.i386SysV Cell).toPair = (12, 4) := by decide +kernel
example : (layoutOf Event).toPair = (20, 4) := by decide +kernel
example : (layoutIn Target.x86_64SysV Event).toPair = (40, 8) := by decide +kernel
example : Event.tagValue (Event.variant .endOfStream) = -128 := by decide +kernel
example : Cell.tagValue (Cell.variant (.bytes 0 ⟨0⟩)) = 7 := rfl
example : Cell.tags.index? 3 = none := by decide +kernel

theorem cell_roundtrip (x : Cell) :
    Cell.tags.index? (Cell.tagValue (Cell.variant x)) = some (Cell.variant x) :=
  Cell.tags.index_value _

theorem tree_geometry {A : Type} (abi : A) [ABI.Aligned abi ScalarABI.CScalar] :
    (treeIn abi Cell).layout = layoutIn abi Cell := HasLayoutTreeIn.layout_eq

theorem selected_geometry : (treeOf Event).layout = layoutIn Target.i386SysV Event :=
  HasLayoutTree.layout_eq (T := Event)

private def labelPath : LayoutTree.Tree ScalarABI.CScalar → List Nat → List String
  | .named s t, path => s :: labelPath t path
  | .record _ _ n fields, i :: rest =>
    if h : i < n then labelPath (fields ⟨i, h⟩) rest else []
  | _, _ => []

example : labelPath (treeOf Row) [1,1,1,1] = ["cell","payload","bytes","data"] := by decide +kernel
example : labelPath (treeIn Target.win64 Cell) [1,0,0] = ["payload","numeric","integer"] :=
  by decide +kernel

end Silmaril.CUnion.Examples
