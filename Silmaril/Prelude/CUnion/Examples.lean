module

import Silmaril.Prelude.CUnion.Derive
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

namespace Qualified

@[c_union tagged UInt16 (c.b = 7, «a.b» = 2, a.b = 31)]
inductive Message where
  | a.b (v : UInt8)
  | c.b (v : UInt16)
  | «a.b» (v : UInt32)

example (v : UInt8) : Message.tagValue (Message.variant (Message.a.b v)) = 31 := rfl
example (v : UInt16) : Message.tagValue (Message.variant (Message.c.b v)) = 7 := rfl
example (v : UInt32) : Message.tagValue (Message.variant (Message.«a.b» v)) = 2 := rfl
example : ([0,1,2].map fun i => labelPath (treeOf Message) [1,i]) =
    [["payload","a.b"], ["payload","c.b"], ["payload","«a.b»"]] := by decide +kernel

@[c_union tagged UInt16 (c.b = 7, «a.b» = 2, a.b = 31)]
private inductive Reordered where
  | «a.b» (v : UInt32)
  | a.b (v : UInt8)
  | c.b (v : UInt16)

example : Reordered.tags.index? 2 = some 0 ∧ Reordered.tags.index? 31 = some 1 ∧
    Reordered.tags.index? 7 = some 2 := by decide +kernel
example : ([0,1,2].map fun i => labelPath (treeIn Target.i386SysV Reordered) [1,i]) =
    [["payload","«a.b»"], ["payload","a.b"], ["payload","c.b"]] := by decide +kernel

@[c_union]
private inductive Bare where
  | a.b (v : UInt8)
  | c.b (v : UInt16)
  | «a.b» (v : UInt32)

example : ([0,1,2].map fun i => labelPath (treeOf Bare) [i]) =
    [["a.b"], ["c.b"], ["«a.b»"]] := by decide +kernel

end Qualified

@[c_union]
inductive Binders where
  | arrows : UInt8 → UInt16 → Binders
  | unnamed (_ : UInt8) (_ : UInt16) (x : UInt32)
  | mixed : UInt8 → (a : UInt8) → (field0 : UInt16) → Binders
  | repeated (x : UInt8) (x : UInt16) (field1 : UInt8) (field1_1 : UInt32)

example : ([0,1].map fun i => labelPath (treeOf Binders) [0,i]) =
    [["arrows","field0"], ["arrows","field1"]] := by decide +kernel
example : ([0,1,2].map fun i => labelPath (treeOf Binders) [1,i]) =
    [["unnamed","field0"], ["unnamed","field1"], ["unnamed","x"]] := by decide +kernel
example : ([0,1,2].map fun i => labelPath (treeOf Binders) [2,i]) =
    [["mixed","field0_1"], ["mixed","a"], ["mixed","field0"]] := by decide +kernel
example : ([0,1,2,3].map fun i => labelPath (treeIn Target.i386SysV Binders) [3,i]) =
    [["repeated","x"], ["repeated","field1_2"], ["repeated","field1"], ["repeated","field1_1"]] :=
  by decide +kernel

end Silmaril.CUnion.Examples
