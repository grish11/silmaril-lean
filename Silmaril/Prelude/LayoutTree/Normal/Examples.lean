module

import Silmaril.Prelude.LayoutTree.Normal.Family
import Silmaril.Prelude.CLayout.Examples
import Silmaril.Prelude.ByteStruct.Derive

/-! Codec-independent consumers of both optional interfaces. -/

namespace Silmaril.LayoutTree.Normal.Examples
open ScalarABI (Target CScalar)

inductive Inner
instance : CLayout.HasType Inner := ⟨CLayout.Examples.inner.ty⟩
instance {A : Type} (abi : A) [ABI.Aligned abi CScalar] : HasConjLayoutTreeIn abi Inner CScalar :=
  ⟨rfl⟩

example : (conjOf Inner).flatten.map (·.offset) = [0, 8] := by decide +kernel
example : (conjIn Target.win64 Inner).flatten.map (·.offset) = [0, 4] := by decide +kernel

inductive Packet
instance : CLayout.HasType Packet := ⟨(CLayout.Examples.envelope true).ty⟩
example : (dnfOf Packet).layout = layoutOf Packet := treeOf_layout Packet
example : (dnfIn Target.win64 Packet).layout = layoutIn Target.win64 Packet := treeIn_layout _ _
example : ¬ HasConjLayoutTree Packet CScalar :=
  fun h => (by decide +kernel : (treeOf Packet).ty.structOnly ≠ true) h.structOnly
#check_failure conjIn Target.win64 Packet

@[c_struct layout=Target.i386SysV] structure Pair where
  flag : UInt8
  value : UInt64

@[c_struct layout=Target.i386SysV] structure Nested where
  pair : Pair
  endTag : UInt8

example : (conjOf Nested).flatten.map (·.offset) = [0, 4, 12] := by decide +kernel
example : (conjIn Target.x86_64SysV Nested).flatten.map (·.offset) = [0, 8, 16] :=
  by decide +kernel
example {A : Type} (abi : A) [ABI.Aligned abi CScalar] :
    HasConjLayoutTreeIn abi Nested CScalar := inferInstance
example : HasConjLayoutTree UInt32 CScalar := inferInstance

inductive EmptyArray
instance : CLayout.HasType EmptyArray := ⟨.array CLayout.Examples.payload.ty 0⟩
@[c_struct] structure Hidden where
  items : EmptyArray

#check_failure conjOf Hidden
#check_failure conjIn Target.win64 Hidden
example : (dnfOf Hidden).layout = layoutOf Hidden := dnfOf_layout _

-- A custom default can contain a union even when the explicit ABI has a product.
section
local instance : HasLayout Nested := ⟨layoutOf Packet⟩
local instance : HasLayoutTree Nested CScalar := ⟨treeOf Packet, treeOf_layout Packet⟩
#check_failure conjOf Nested
end

example : (CLayout.Ty.array CLayout.Examples.payload.ty 0).structOnly = false := rfl

-- A projection uses the tree's original selection and its shared storage.
example (k : (dnfOf Packet).alternatives.Index) :
    UnionLike.arm (dnfOf Packet) k = (dnfOf Packet).select k := rfl

def marks : List Span := [⟨1, 2⟩, ⟨8, 0⟩]
example : UnionLike.arm (LayoutFamily.singleton marks) () = marks := rfl
example : OffsetSet.FitsUpTo marks (LayoutLike.layout marks).size :=
  UnionLike.spans_fit (LayoutFamily.singleton marks) ()

#check_failure UnionLike.arm marks ()
section
open scoped UnionLike.Singleton
example : UnionLike.arm marks () = marks := rfl
example : OffsetSet.FitsUpTo marks (LayoutLike.layout marks).size :=
  UnionLike.spans_fit marks ()
example (k : (dnfOf Packet).alternatives.Index) :
    UnionLike.arm (dnfOf Packet) k = (dnfOf Packet).select k := rfl
#check_failure UnionLike.arm (OffsetSet.Placement.Field.packed 1) ()

-- The more specific instance keeps even an empty index set.
local instance : UnionLike (List Span) (List Span) where
  Index _ := Fin 0
  packed _ := true
  arm _ := Fin.elim0
  bound _ k := Fin.elim0 k
example : UnionLike.Index marks = Fin 0 := rfl
end
#check_failure UnionLike.arm marks ()

def codes : TypeFamily Bool := ⟨fun b => if b then UInt64 else UInt8⟩
instance (abi : Target) (b : Bool) : HasLayoutIn abi (codes.El b) := by
  cases b <;> simp [codes] <;> infer_instance
def arms := LayoutFamily.ofFin (codes.layouts ∘ [false, true, false].get)
example : (LayoutLike.layout arms).toPair = (8, 8) := by decide +kernel
example : (UnionLike.arm arms (2 : Fin 3)).size = 1 := by decide +kernel
example : (LayoutFamily.ofFin (codes.layoutsIn Target.i386SysV ∘ [true].get)).layout.align = 4 :=
  by decide +kernel

def short : Layout := ⟨3, 4, by decide⟩
example : (LayoutFamily.singleton short).layout.size = 3 := rfl
example : (LayoutFamily.ofList [short]).layout.size = 4 := by decide +kernel
example : (LayoutFamily.ofList [short] true).layout.align = 1 := by decide +kernel
example : (LayoutFamily.ofList ([] : List Layout)).layout.toPair = (0, 1) := by decide +kernel

def slots : LayoutFamily Nat Layout :=
  ⟨.packed 8, false, fun k => .packed (k % 9), fun k =>
    ⟨Nat.le_of_lt_succ (Nat.mod_lt k (by decide)), Nat.dvd_refl _⟩⟩
example (k : Nat) : (UnionLike.arm slots k).size ≤ 8 := UnionLike.size_le slots k
example : ¬ ∃ l : Layout, ∀ k : Nat, Layout.Refines l (.packed k) := by
  rintro ⟨l, h⟩
  exact Nat.not_succ_le_self _ (h (l.size + 1)).1

end Silmaril.LayoutTree.Normal.Examples
