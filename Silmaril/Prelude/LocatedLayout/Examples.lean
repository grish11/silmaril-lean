module

import Silmaril.Prelude.LocatedLayout.CLayout
meta import Silmaril.Prelude.LocatedLayout.CLayout
import Silmaril.Prelude.CLayout.Examples
meta import Silmaril.Prelude.CLayout.Examples

/-! Geometry-only clients, including the records from the C compiler fixtures. -/

namespace Silmaril.LocatedLayout.Examples
open ScalarABI (Target)
open CLayout.Examples (envelope payload)

def packet := (envelope false).defaultLayout
def placed : Based (CLayout.Layout 4) := ⟨packet, ⟨4096, by decide +kernel⟩⟩

example : (placed.member 2).span = ⟨4120, 32⟩ := by decide +kernel
example : (placed.member 2).span.Within (origin placed).span := placed.member_within 2
example : OffsetSet.Fits (absolute placed) 4096 4160 := absolute_fits placed
#guard (absolute placed).spans.map Span.start == [4096, 4104, 4120, 4152]
#guard (Based.at? packet 4097).isNone
#guard (absolute (placed.move ⟨64, by decide +kernel⟩)).spans.map Span.start ==
  [4160, 4168, 4184, 4216]

def packedPacket : Based (CLayout.Layout 4) :=
  ⟨(envelope true).defaultLayout, ⟨4096, by decide +kernel⟩⟩

example : (packedPacket.member 1).base.val = 4097 := by decide +kernel
example : (packedPacket.member 1).layout.align = 1 := by decide +kernel
#guard ((Based.at? payload.defaultLayout 16).map fun x =>
  (x.member 0).base.val == (x.member 1).base.val) == some true

-- Arbitrary finite providers get the least bounding width, including empty markers.
def markers : List Span := [⟨2, 3⟩, ⟨8, 0⟩]
#guard (LayoutLike.layout markers).toPair == (8, 1)
#guard (LayoutLike.layout ([] : List Span)).toPair == (0, 1)
#guard (Offsets.of? (.packed 7) markers).isNone
#guard (Offsets.of? (.packed 8) markers).isSome
#guard ((Based.at? markers 13).map fun x => (absolute x).spans) == some [⟨15, 3⟩, ⟨21, 0⟩]
#guard (at? (Layout.ofSizeAlign 0 16) 32).isSome

def pagePacket : PageAligned (CLayout.Layout 4) := ⟨packet⟩
#guard (Based.at? pagePacket 8).isNone
#guard (Based.at? pagePacket 4096).isSome

-- Width stays four even when the least aligned stride becomes twelve.
example : ¬ ((4 : Alignment) ≤ 6) ∧ ¬ ((6 : Alignment) ≤ 4) := by decide
example : (layoutOf (MinAligned 6 UInt32)).toPair = (4, 12) := by decide
example : stride (layoutOf (MinAligned 6 UInt32)) = 12 := by decide
example : (layoutOf (MaxAligned 6 UInt32)).align = 2 := by decide
example : IsUnaligned (layoutOf (Unaligned UInt32)) := inferInstance
example : Below (layoutIn Target.i386SysV (MaxAligned 6 UInt64)) 6 := inferInstance
example : Above (layoutOf (MinAligned 6 UInt32)) 6 := inferInstance
example : (layoutOf (CacheAligned UInt32)).align = 64 := by decide
example : (layoutOf (LargePageAligned UInt32)).align = 2^21 := by decide +kernel
example : (layoutOf (HugePageAligned UInt32)).align = 2^30 := by decide +kernel

-- A byte beyond the aligned base need not itself be aligned.
def firstWord : Location (layoutOf (MinAligned 6 UInt32)) :=
  ⟨⟨12, by decide⟩, ⟨3, by decide⟩⟩
example : (firstWord.weaken (minimum_stronger (layoutOf UInt32) 6)).address = 15 := rfl

-- A selected default can differ from an explicit query even on the same target.
inductive Header
instance : HasLayout Header := ⟨.packed 7⟩
instance : HasLayoutIn Target.x86_64SysV Header := ⟨Layout.ofSizeAlign 8 4⟩
example : (layoutOf (PageAligned Header)).toPair = (7, 4096) := by decide
example : (layoutIn Target.x86_64SysV (PageAligned Header)).toPair = (8, 4096) := by decide

inductive Board where | custom
instance : HasLayoutIn Board.custom Header := ⟨Layout.ofSizeAlign 12 4⟩
instance : BoundaryPolicy Board.custom where
  multiple
    | .page => 16384
    | b => BoundaryPolicy.multiple (abi := Target.x86_64SysV) b

example : (layoutIn Board.custom (PageAligned Header)).toPair = (12, 16384) := by decide
#check_failure layoutIn Target.win64 (PageAligned UInt32)
#check_failure layoutIn Target.win64 (Fixed 4 Header)
#check_failure (0 : Alignment)

inductive Opaque
instance : HasPartialLayoutIn Target.x86_64SysV Opaque := ⟨.error .opaque⟩
instance : HasPartialLayoutIn Board.custom Opaque := ⟨.error .unknown⟩

example : partialLayoutOf (CacheAligned Opaque) = .error .opaque := rfl
example : partialLayoutIn Board.custom (Unaligned Opaque) = .error .unknown := rfl
example : partialLayoutOf (PageAligned Header) = .ok (layoutOf (PageAligned Header)) := rfl
#check_failure layoutOf (Fixed 8 Opaque)

end Silmaril.LocatedLayout.Examples
